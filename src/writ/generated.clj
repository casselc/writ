(ns writ.generated
  "Run Writ laws from derived or caller-owned value domains.

  Writ remains authoritative for the law and its binding types. Domains may
  use Writ's portable structural profile or explicitly select how quantified
  bindings are generated; the backend owns generation and shrinking. Malli
  support is optional and resolved only when requested."
  (:require [clojure.test.check :as tc]
            [clojure.test.check.generators :as gen]
            [clojure.test.check.properties :as prop]
            [writ.hegel :as hegel]
            [writ.spec :as spec]))

(def ^:private format-version 1)
(def ^:private backends #{:test-check :hegel})
(def ^:private coverage-keys
  #{:min-hypothesis-true :min-hypothesis-false :min-conclusion-checks
    :max-discard-ratio})
(def ^:private option-keys
  #{:backend :target :laws :domains :law-coverage :run-options
    :backend-options :target-mode})
(def ^:private coverage-count-keys
  [:min-hypothesis-true :min-hypothesis-false :min-conclusion-checks])
(def ^:private run-option-keys #{:test-cases :seed})
(def ^:private derived-domain-keys #{:from :overrides})
(def ^:private derived-domain-profile :portable-structural-v1)

(defn- usage! [reason data]
  (throw (ex-info "cannot run generated Writ laws"
                  (assoc data
                         :type ::invalid-generated-check
                         :writ/usage-error? true
                         :reason reason))))

(defn- resolve-symbol [sym integration]
  (try
    (let [resolved (requiring-resolve sym)]
      (when-not (ifn? resolved)
        (usage! :incompatible-integration
                {:integration integration :capability sym}))
      resolved)
    (catch java.io.FileNotFoundException error
      (throw (ex-info (str (name integration) " is unavailable")
                      {:type ::integration-unavailable
                       :writ/usage-error? true
                       :reason :integration-unavailable
                       :integration integration}
                      error)))))

(defn- check-option-envelope! [opts]
  (when-not (map? opts)
    (usage! :invalid-options {:options opts}))
  (when-let [unknown (seq (remove option-keys (keys opts)))]
    (usage! :unknown-options {:options (vec (sort-by pr-str unknown))}))
  (when-not (contains? backends (:backend opts))
    (usage! :invalid-backend {:backend (:backend opts)
                              :supported (vec (sort backends))})))

(defn- check-law-selection! [opts]
  (when-not (and (vector? (:laws opts))
                 (seq (:laws opts))
                 (every? symbol? (:laws opts)))
    (usage! :invalid-laws {:laws (:laws opts)}))
  (when-not (= (count (:laws opts)) (count (distinct (:laws opts))))
    (usage! :duplicate-laws {:laws (:laws opts)})))

(defn- check-domains-option! [opts]
  (when-not (map? (:domains opts))
    (usage! :invalid-domains {:domains (:domains opts)})))

(defn- check-coverage-requirement! [law requirements]
  (when-not (and (map? requirements) (seq requirements))
    (usage! :invalid-law-coverage {:law law}))
  (when-let [unknown (seq (remove coverage-keys (keys requirements)))]
    (usage! :unknown-law-coverage-options
            {:law law :options (vec (sort-by str unknown))}))
  (doseq [key coverage-count-keys
          :when (contains? requirements key)]
    (when-not (and (integer? (get requirements key))
                   (pos? (get requirements key)))
      (usage! :invalid-law-coverage-count {:law law :requirement key})))
  (when (contains? requirements :max-discard-ratio)
    (let [ratio (:max-discard-ratio requirements)]
      (when-not (and (number? ratio)
                     (<= 0.0 (double ratio) 1.0)
                     (< ##-Inf (double ratio) ##Inf))
        (usage! :invalid-discard-ratio {:law law})))))

(defn- check-coverage-options! [opts]
  (when (contains? opts :law-coverage)
    (let [coverage (:law-coverage opts)
          selected (set (:laws opts))]
      (when-not (map? coverage)
        (usage! :invalid-law-coverage {}))
      (when-let [unknown (seq (remove selected (keys coverage)))]
        (usage! :unknown-law-coverage
                {:laws (vec (sort-by str unknown))}))
      (doseq [[law requirements] coverage]
        (check-coverage-requirement! law requirements)))))

(defn- check-option-maps! [opts]
  (when-not (map? (get opts :run-options {}))
    (usage! :invalid-run-options {}))
  (when-not (map? (get opts :backend-options {}))
    (usage! :invalid-backend-options {})))

(defn- check-target-option! [opts]
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (usage! :invalid-target {:target (:target opts)}))
  (when-not (contains? #{nil :source-checked :runtime} (:target-mode opts))
    (usage! :invalid-target-mode
            {:target-mode (:target-mode opts)
             :supported [:runtime :source-checked]})))

(defn- check-run-option-values! [opts]
  (let [run-options (get opts :run-options {})]
    (when-let [unknown (seq (remove run-option-keys (keys run-options)))]
      (usage! :unknown-run-options
              {:options (vec (sort-by pr-str unknown))}))
    (when (and (contains? run-options :test-cases)
               (not (and (integer? (:test-cases run-options))
                         (pos? (:test-cases run-options)))))
      (usage! :invalid-test-cases {:test-cases (:test-cases run-options)}))
    (when (and (contains? run-options :seed)
               (not (integer? (:seed run-options))))
      (usage! :invalid-seed {:seed (:seed run-options)}))))

(defn- checked-options [opts]
  (check-option-envelope! opts)
  (check-law-selection! opts)
  (check-domains-option! opts)
  (check-coverage-options! opts)
  (check-option-maps! opts)
  (check-target-option! opts)
  (check-run-option-values! opts)
  opts)

(defn- checked-law-coverage [plan coverage]
  (let [by-law (into {} (map (juxt :id identity)) (:laws plan))]
    (doseq [[law requirements] coverage
            :let [logic (get-in by-law [law :logic :kind])]]
      (when (and (= :unconditional logic)
                 (some #(contains? requirements %)
                       [:min-hypothesis-true :min-hypothesis-false
                        :max-discard-ratio]))
        (usage! :inapplicable-law-coverage
                {:law law :logic logic
                 :options (vec (sort-by str
                                        (filter #(contains? requirements %)
                                                [:min-hypothesis-true
                                                 :min-hypothesis-false
                                                 :max-discard-ratio])))})))
    coverage))

(declare checked-binding-domain)

(defn- checked-derived-override [{:keys [id bindings]} override]
  (let [names (mapv :name bindings)
        known (set names)]
    (when-not (map? override)
      (usage! :invalid-derived-law-override {:law id :override override}))
    (if (= #{:malli} (set (keys override)))
      {:shape :binding-map :bindings names
       :kind :malli :schema (:malli override)}
      (let [unknown (vec (sort-by str (remove known (keys override))))]
        (when (seq unknown)
          (usage! :unknown-derived-binding-overrides
                  {:law id :bindings unknown}))
        (when (empty? override)
          (usage! :empty-derived-law-override {:law id}))
        {:shape :mixed
         :bindings names
         :types (mapv :type bindings)
         :overrides
         (into {}
               (map (fn [[binding _]]
                      (let [domain (checked-binding-domain id override binding)]
                        [binding (dissoc domain :binding)])))
               override)}))))

(defn- derived-domains [plan domains]
  (when-let [unknown (seq (remove derived-domain-keys (keys domains)))]
    (usage! :unknown-derived-domain-options
            {:options (vec (sort-by pr-str unknown))}))
  (when-not (= :writ (:from domains))
    (usage! :invalid-derived-domain-source
            {:source (:from domains) :supported [:writ]}))
  (let [overrides (get domains :overrides {})]
    (when-not (map? overrides)
      (usage! :invalid-derived-overrides {:overrides overrides}))
    (let [laws-by-id (into {} (map (juxt :id identity)) (:laws plan))
          unknown (vec (sort-by str (remove (set (keys laws-by-id))
                                            (keys overrides))))]
      (when (seq unknown)
        (usage! :unknown-derived-law-overrides {:laws unknown}))
      (into {}
            (map (fn [{:keys [id bindings] :as law}]
                   [id (if (contains? overrides id)
                         (checked-derived-override law (get overrides id))
                         {:shape :writ
                          :bindings (mapv :name bindings)
                          :types (mapv :type bindings)})]))
            (:laws plan)))))

(defn- checked-binding-domain [law provided binding]
  (let [descriptor (get provided binding)]
    (when-not (and (map? descriptor)
                   (= #{:malli} (set (keys descriptor))))
      (usage! :invalid-domain
              {:law law :binding binding :domain descriptor
               :supported [:malli]}))
    {:binding binding :kind :malli :schema (:malli descriptor)}))

(defn- checked-explicit-law-domain [{:keys [id bindings]} domains]
  (let [provided (get domains id)
        expected (mapv :name bindings)
        expected-set (set expected)]
    (when-not (map? provided)
      (usage! :invalid-law-domains {:law id :domains provided}))
    (if (= #{:malli} (set (keys provided)))
      {:shape :binding-map :bindings expected
       :kind :malli :schema (:malli provided)}
      (let [actual-set (set (keys provided))]
        (when-not (= expected-set actual-set)
          (usage! :domain-binding-mismatch
                  {:law id
                   :missing (vec (sort-by str (remove actual-set expected-set)))
                   :unknown (vec (sort-by str (remove expected-set actual-set)))}))
        {:shape :bindings
         :bindings expected
         :domains (mapv #(checked-binding-domain id provided %) expected)}))))

(defn- explicit-domains [plan domains]
  (let [law-ids (mapv :id (:laws plan))
        expected-laws (set law-ids)
        actual-laws (set (keys domains))]
    (when-not (= expected-laws actual-laws)
      (usage! :domain-law-mismatch
              {:missing (vec (sort-by str (remove actual-laws expected-laws)))
               :unknown (vec (sort-by str (remove expected-laws actual-laws)))}))
    (into {}
          (map (fn [{:keys [id] :as law}]
                 [id (checked-explicit-law-domain law domains)]))
          (:laws plan))))

(defn- checked-domains [plan domains]
  (if (contains? domains :from)
    (derived-domains plan domains)
    (explicit-domains plan domains)))

(defn- domain-provenance [compiled]
  (into (sorted-map)
        (map (fn [[law domain]]
               [law
                (case (:shape domain)
                  :binding-map
                  (select-keys domain [:shape :kind :bindings])

                  :writ
                  {:shape :bindings
                   :source :writ
                   :profile derived-domain-profile
                   :bindings
                   (mapv (fn [[binding declared-type]]
                           {:binding binding :declared-type declared-type})
                         (map vector (:bindings domain) (:types domain)))}

                  :mixed
                  {:shape :bindings
                   :source :mixed
                   :profile derived-domain-profile
                   :bindings
                   (mapv (fn [[binding declared-type]]
                           (if (contains? (:overrides domain) binding)
                             {:binding binding :source :malli}
                             {:binding binding :source :writ
                              :declared-type declared-type}))
                         (map vector (:bindings domain) (:types domain)))}

                  (mapv #(select-keys % [:binding :kind])
                        (:domains domain)))]))
        compiled))

(defn- writ-simple-symbol? [value]
  (and (symbol? value) (nil? (namespace value))))

(defn- applied-type [type]
  (if (and (seq? type) (seq type))
    [(first type) (vec (rest type))]
    [type []]))

(defn- substitute-type [type substitution]
  (cond
    (symbol? type) (get substitution type type)
    (seq? type) (apply list (map #(substitute-type % substitution) type))
    :else type))

(defn- instantiated-type [type arguments]
  (if (seq arguments) (apply list type arguments) type))

(defn- portable-string []
  (gen/fmap #(apply str %) (gen/vector gen/char-alphanumeric)))

(defn- portable-keyword []
  (gen/fmap (comp keyword #(apply str %))
            (gen/not-empty (gen/vector gen/char-alphanumeric 0 20))))

(defn- simple-writ-generator [type]
  (case type
    Int (gen/sized #(gen/choose (- %) %))
    Nat (gen/sized #(gen/choose 0 %))
    Bool gen/boolean
    String (portable-string)
    Char gen/char
    Keyword (portable-keyword)
    Unit (gen/return nil)
    nil))

(declare writ-type-generator)

(defn- tuple-generator [generators]
  (apply gen/tuple generators))

(defn- fixed-map-generator [types shape stack]
  (let [entries (vec (sort-by (comp pr-str key) shape))
        generators (mapv #(writ-type-generator types (val %) stack) entries)]
    (when (every? some? generators)
      (gen/fmap (fn [values]
                  (into {} (map (fn [[entry value]] [(key entry) value])
                                (map vector entries values))))
                (tuple-generator generators)))))

(defn- collection-generator [types type stack]
  (let [[kind & arguments] type
        compile #(writ-type-generator types % stack)]
    (case kind
      Opt (when-let [generator (compile (first arguments))]
            (gen/frequency [[1 (gen/return nil)] [3 generator]]))
      Tuple (let [generators (mapv compile arguments)]
              (when (every? some? generators)
                (tuple-generator generators)))
      Or (let [generators (mapv compile arguments)]
           (when (and (seq generators) (every? some? generators))
             (gen/one-of generators)))
      Vec (some-> (compile (first arguments)) gen/vector)
      List (some-> (compile (first arguments)) gen/list)
      Set (some-> (compile (first arguments)) gen/set)
      Map (let [[key-type value-type] arguments
                key-generator (compile key-type)
                value-generator (compile value-type)]
            (when (and key-generator value-generator)
              (gen/map key-generator value-generator)))
      nil)))

(defn- constructor-generator
  [types declared-type arguments stack substitution self-generator
   {:keys [tag fields]}]
  (let [self-type (instantiated-type declared-type arguments)
        fields (mapv #(substitute-type % substitution) fields)
        generators
        (mapv (fn [field]
                (if (= self-type field)
                  self-generator
                  (writ-type-generator types field (conj stack declared-type))))
              fields)]
    (when (every? some? generators)
      (if (seq generators)
        (gen/fmap #(into [tag] %) (tuple-generator generators))
        (gen/return [tag])))))

(defn- one-of-generators [generators]
  (when (and (seq generators) (every? some? generators))
    (if (= 1 (count generators))
      (first generators)
      (gen/one-of generators))))

(defn- constructor-generators
  [types declared-type arguments stack substitution self-generator constructors]
  (mapv #(constructor-generator types declared-type arguments stack
                                substitution self-generator %)
        constructors))

(defn- recursive-data-generator
  [types declared-type arguments stack substitution leaf branches]
  (let [branch (fn [child]
                 (one-of-generators
                  (constructor-generators types declared-type arguments stack
                                          substitution child branches)))]
    ;; Probe once so unsupported nested or mutually recursive fields fail
    ;; deterministically before generation starts.
    (when (branch (gen/return ::recursive-reference))
      (gen/recursive-gen branch leaf))))

(defn- data-generator [types declared-type arguments stack]
  (when-let [{:keys [kind parameters constructors]} (get types declared-type)]
    (when (and (= :data kind)
               (= (count parameters) (count arguments))
               (not (contains? stack declared-type)))
      (let [substitution (zipmap parameters arguments)
            self-type (instantiated-type declared-type arguments)
            recursive? (fn [{:keys [fields]}]
                         (some #(= self-type
                                   (substitute-type % substitution))
                               fields))
            leaves (vec (remove recursive? constructors))
            branches (vec (filter recursive? constructors))
            leaf (one-of-generators
                  (constructor-generators types declared-type arguments stack
                                          substitution nil leaves))]
        (when leaf
          (if (seq branches)
            (recursive-data-generator types declared-type arguments stack
                                      substitution leaf branches)
            leaf))))))

(defn- refinement-generator [types declared-type arguments stack]
  (when-let [{:keys [kind base generate]} (get types declared-type)]
    (when (and (= :refinement kind)
               (empty? arguments)
               (not (contains? stack declared-type)))
      (case (:kind generate)
        :base (writ-type-generator types base (conj stack declared-type))
        :range (when (= 'Double base)
                 (gen/double* {:min (:min generate)
                               :max (:max generate)
                               :infinite? false
                               :NaN? false}))
        nil))))

(defn- writ-type-generator [types type stack]
  (or (simple-writ-generator type)
      (when (or (keyword? type) (number? type) (string? type)
                (boolean? type) (char? type) (nil? type))
        (gen/return type))
      (when (map? type) (fixed-map-generator types type stack))
      (when (seq? type) (collection-generator types type stack))
      (let [[name arguments] (applied-type type)]
        (when (writ-simple-symbol? name)
          (or (refinement-generator types name arguments stack)
              (data-generator types name arguments stack))))))

(defn- writ-law-generators [plan law domain]
  (let [generators
        (mapv (fn [binding type]
                (when-not (contains? (:overrides domain) binding)
                  (writ-type-generator (:types plan) type #{})))
              (:bindings domain) (:types domain))]
    (when-let [index
               (first
                (keep-indexed
                 (fn [index generator]
                   (when (and (nil? generator)
                              (not (contains? (:overrides domain)
                                              (nth (:bindings domain) index))))
                     index))
                 generators))]
      (usage! :unsupported-writ-domain
              {:law (:id law)
               :binding (nth (:bindings domain) index)
               :declared-type (nth (:types domain) index)
               :profile derived-domain-profile
               :remedy :supply-domain-override}))
    generators))

(defn- prepare-derived-domains [plan compiled]
  (let [laws-by-id (into {} (map (juxt :id identity)) (:laws plan))]
    (into {}
          (map (fn [[law-id domain]]
                 [law-id
                  (cond-> domain
                    (contains? #{:writ :mixed} (:shape domain))
                    (assoc :generators
                           (writ-law-generators plan
                                                (get laws-by-id law-id)
                                                domain)))]))
          compiled)))

(defn- test-check-malli-capabilities []
  {:generator (resolve-symbol 'malli.generator/generator :malli)
   :validate (resolve-symbol 'malli.core/validate :malli)})

(defn- hegel-malli-capabilities [binding-map?]
  (cond-> {:generator (resolve-symbol 'hegel.malli/generator :jolt-hegel)
           :tuple* (resolve-symbol 'hegel.generator/tuple* :jolt-hegel)
           :validate (resolve-symbol 'malli.core/validate :malli)}
    binding-map?
    (assoc :fmap (resolve-symbol 'hegel.generator/fmap :jolt-hegel))))

(defn- checked-binding-values [law bindings input]
  (when-not (map? input)
    (usage! :invalid-binding-map-value
            {:law law :expected-bindings bindings :value input}))
  (let [expected (set bindings)
        actual (set (keys input))]
    (when-not (= expected actual)
      (usage! :binding-map-key-mismatch
              {:law law
               :missing (vec (sort-by str (remove actual expected)))
               :unknown (vec (sort-by str (remove expected actual)))})))
  (mapv input bindings))

(defn- values->input [{:keys [bindings]} values]
  (zipmap bindings values))

(defn- exact-binding-input? [domain input]
  (and (map? input) (= (set (:bindings domain)) (set (keys input)))))

(defn- writ-domain-verdict [domain input]
  (if (exact-binding-input? domain input)
    {:checked? true
     :valid? true
     :source :writ
     :profile derived-domain-profile
     :basis :writ-evaluator
     :bindings (into (sorted-map)
                     (map (fn [[binding declared-type]]
                            [binding {:valid? true
                                      :declared-type declared-type}])
                          (map vector (:bindings domain) (:types domain))))}
    {:checked? false :source :writ
     :profile derived-domain-profile :reason :no-exact-binding-input}))

(defn- mixed-domain-verdict [validate domain input]
  (if (exact-binding-input? domain input)
    (let [bindings
          (into (sorted-map)
                (map (fn [[binding declared-type]]
                       (if-let [override (get (:overrides domain) binding)]
                         [binding {:source :malli
                                   :valid? (boolean
                                            (validate (:schema override)
                                                      (get input binding)))}]
                         [binding {:source :writ :valid? true
                                   :declared-type declared-type
                                   :basis :writ-evaluator}])))
                (map vector (:bindings domain) (:types domain)))]
      {:checked? true
       :valid? (every? :valid? (vals bindings))
       :source :mixed
       :profile derived-domain-profile
       :bindings bindings})
    {:checked? false :source :mixed
     :profile derived-domain-profile :reason :no-exact-binding-input}))

(defn- domain-verdict [validate domain input]
  (case (:shape domain)
    :writ (writ-domain-verdict domain input)

    :binding-map
    {:valid? (boolean (validate (:schema domain) input))
     :shape :binding-map}

    :mixed (mixed-domain-verdict validate domain input)

    (let [bindings
          (into (sorted-map)
                (map (fn [{:keys [binding schema]}]
                       [binding (boolean (validate schema (get input binding)))]))
                (:domains domain))]
      {:valid? (every? true? (vals bindings))
       :bindings bindings})))

(defn- quick-check [test-cases property options]
  (apply tc/quick-check test-cases property (mapcat identity options)))

(defn- empty-path-counts []
  {:hypothesis-true 0 :hypothesis-false 0 :unconditional 0
   :conclusion-passed 0 :conclusion-failed 0})

(defn- observe-verdict [counts {:keys [result path]}]
  (cond-> (update counts path (fnil inc 0))
    (not= :hypothesis-false path)
    (update (if (= :fail result) :conclusion-failed :conclusion-passed)
            (fnil inc 0))))

(defn- coverage-verdict [law logic counts requirements confirmed?]
  (let [conclusion-checks (+ (:conclusion-passed counts)
                             (:conclusion-failed counts))
        total (+ (:hypothesis-true counts) (:hypothesis-false counts))
        discard-ratio (when (pos? total)
                        (/ (double (:hypothesis-false counts)) total))
        actual {:hypothesis-true (:hypothesis-true counts)
                :hypothesis-false (:hypothesis-false counts)
                :conclusion-checks conclusion-checks
                :conclusion-passed (:conclusion-passed counts)
                :conclusion-failed (:conclusion-failed counts)
                :discard-ratio discard-ratio}
        checks
        (mapv
         (fn [[key expected]]
           (let [[actual-key comparison]
                 (case key
                   :min-hypothesis-true [:hypothesis-true >=]
                   :min-hypothesis-false [:hypothesis-false >=]
                   :min-conclusion-checks [:conclusion-checks >=]
                   :max-discard-ratio [:discard-ratio <=])
                 observed (get actual actual-key)
                 passed? (and (some? observed) (comparison observed expected))]
             {:requirement key :expected expected :actual observed
              :passed? (boolean passed?)}))
         (sort-by key requirements))]
    {:law law
     :logic logic
     :scope :generation-only
     :confirmed? (boolean confirmed?)
     :counts actual
     :requirements requirements
     :checks checks
     :passed? (and confirmed? (every? :passed? checks))}))

(defn- test-check-input [plan-law domain generator]
  (case (:shape domain)
    :writ
    {:generators (:generators domain) :values vec}

    :mixed
    {:generators
     (mapv (fn [binding derived]
             (if-let [override (get (:overrides domain) binding)]
               (generator (:schema override))
               derived))
           (:bindings domain) (:generators domain))
     :values vec}

    :binding-map
    {:generators
     [(gen/fmap #(checked-binding-values (:id plan-law) (:bindings domain) %)
                (generator (:schema domain)))]
     :values first}

    {:generators (mapv #(generator (:schema %)) (:domains domain))
     :values vec}))

(defn- test-check-coverage [plan-law generators generated->values
                            test-cases options requirements]
  (let [counts (atom (empty-path-counts))
        property (prop/for-all* generators
                   (fn [& generated]
                     (swap! counts observe-verdict
                            ((:evaluate! plan-law)
                             (generated->values generated)))
                     true))
        result (quick-check test-cases property options)
        confirmed? (and (true? (:pass? result))
                        (= test-cases (:num-tests result)))]
    (coverage-verdict (:id plan-law) (get-in plan-law [:logic :kind])
                      @counts requirements confirmed?)))

(defn- test-check-law [plan-law domain run-options backend-options
                       capabilities requirements]
  (let [{:keys [generator validate]} capabilities
        {:keys [generators] :as generated-input}
        (test-check-input plan-law domain generator)
        generated->values (:values generated-input)
        property (prop/for-all* generators
                   (fn [& generated]
                     (not= :fail (:result ((:evaluate! plan-law)
                                           (generated->values generated))))))
        test-cases (get run-options :test-cases 100)
        options (cond-> backend-options
                  (contains? run-options :seed)
                  (assoc :seed (:seed run-options)))
        result (quick-check test-cases property options)
        coverage (when requirements
                   (test-check-coverage plan-law generators generated->values
                                        test-cases options requirements))
        ok (and (true? (:pass? result))
                (or (nil? coverage) (:passed? coverage)))]
    (cond-> {:law (:id plan-law)
             :ok ok
             :status (if ok :passed :failed)
             :cases (:num-tests result)
             :seed (:seed result)}
      coverage (assoc :law-coverage coverage)
      (not (:pass? result))
      (assoc
       :failure
       (let [values (generated->values
                     (or (get-in result [:shrunk :smallest])
                         (:fail result)))
             input (values->input domain values)]
         (assoc {:input input
                 :writ-verdict ((:evaluate! plan-law) values)}
                (if (contains? #{:writ :mixed} (:shape domain))
                  :domain :schema)
                (domain-verdict validate domain input)))))))

(defn- test-check-laws [plan compiled opts]
  (let [derived? (every? #(= :writ (:shape %)) (vals compiled))
        capabilities (if derived?
                       {:generator nil :validate nil}
                       (test-check-malli-capabilities))
        runs (mapv (fn [plan-law]
                     (test-check-law plan-law
                                     (get compiled (:id plan-law))
                                     (:run-options opts)
                                     (:backend-options opts)
                                     capabilities
                                     (get (:law-coverage opts)
                                          (:id plan-law))))
                   (:laws plan))
        ok (every? :ok runs)]
    {:ok ok
     :status (if ok :passed :failed)
     :runs runs
     :backend-report {:results runs}}))

(defn- hegel-input-generators [compiled {:keys [generator fmap tuple*]}]
  (into {}
        (keep (fn [[law domain]]
                (case (:shape domain)
                  :binding-map
                  [law (fmap #(checked-binding-values law (:bindings domain) %)
                              (generator (:schema domain)))]

                  :bindings
                  [law (tuple* (mapv #(generator (:schema %))
                                     (:domains domain)))]

                  nil)))
        compiled))

(defn- hegel-binding-generators [compiled generator]
  (into {}
        (keep (fn [[law domain]]
                (when (= :mixed (:shape domain))
                  [law (into {}
                             (map (fn [[binding override]]
                                    [binding (generator (:schema override))]))
                             (:overrides domain))])))
        compiled))

(defn- hegel-failure [run domain validate]
  (let [result (:result run)
        failure (or (first (:failures result)) (first (:final result)))
        data (some-> failure :exception ex-data)
        input (:input data)
        writ-law-failure? (= (:law run) (:writ/law data))]
    (when failure
      (assoc {:input input
              :reproduced? (:reproduced? failure)
              :origin (:hegel/origin data)}
             (if (contains? #{:writ :mixed} (:shape domain))
               :domain :schema)
             (domain-verdict validate domain
                             (if (or (not (contains? #{:writ :mixed}
                                                    (:shape domain)))
                                     writ-law-failure?)
                               input
                               nil))))))

(defn- hegel-laws [spec-ns compiled opts]
  (let [derived? (every? #(= :writ (:shape %)) (vals compiled))
        binding-map? (some #(= :binding-map (:shape %)) (vals compiled))
        {:keys [validate] :as capabilities}
        (if derived?
          {:validate nil}
          (hegel-malli-capabilities binding-map?))
        input-generators (when-not derived?
                           (not-empty
                            (hegel-input-generators compiled capabilities)))
        binding-generators (when-not derived?
                             (not-empty
                              (hegel-binding-generators
                               compiled (:generator capabilities))))
        backend-report
        (hegel/check-laws
         spec-ns
         (cond-> {:laws (:laws opts)
                  :run-options (merge (:run-options opts)
                                      (:backend-options opts))}
           input-generators (assoc :input-generators input-generators)
           binding-generators (assoc :binding-generators binding-generators)
           (contains? opts :target) (assoc :target (:target opts))
           (contains? opts :target-mode)
           (assoc :target-mode (:target-mode opts))
           (contains? opts :law-coverage)
           (assoc :law-coverage (:law-coverage opts))))
        runs (mapv (fn [run]
                     (let [failure (hegel-failure
                                    run (get compiled (:law run)) validate)]
                       (cond-> {:law (:law run)
                                :ok (:ok run)
                                :status (:status run)
                                :seed (get-in run [:result :seed])}
                         (:law-coverage run)
                         (assoc :law-coverage
                                (dissoc (:law-coverage run) :result))
                         failure (assoc :failure failure))))
                   (:runs backend-report))]
    {:ok (:ok backend-report)
     :status (:status backend-report)
     :runs runs
     :backend-report backend-report}))

(defn check-laws
  "Check selected Writ laws using Writ-derived or caller-owned Malli domains.

  `:backend` is `:test-check` or `:hegel`. `:domains` maps every selected law
  either to every quantified binding:

    {'roundtrips {'user {:malli User}}}

  or to one Malli schema for the complete symbol-keyed binding map:

    {'ordered {:malli [:map
                       ['lower :int]
                       ['upper :int]]}}

  Portable Writ structural domains can instead be derived from each law's
  declared binder types:

    {:domains {:from :writ}}

  Malli may override only the bindings Writ cannot or should not derive:

    {:domains {:from :writ
               :overrides {'roundtrips
                           {'user {:malli User}}}}}

  A law-level `{:malli BindingMap}` override replaces that complete law domain
  for correlated inputs while other selected laws remain derived.

  Both backends then compile the same Writ type forms independently. This
  profile covers common scalar, literal, collection, record, and directly
  recursive data shapes. A refinement over `Double` may declare a portable,
  finite inclusive `{:generate {:kind :range :min ... :max ...}}` sampler;
  a literal-true refinement may use `{:generate {:kind :base}}` to reuse that
  structural base. Both compile directly or nested in collections and data.
  Other refinements and unsupported recursive forms require explicit domains
  rather than a silent approximation.

  A whole-binding schema is useful when one portable domain should govern the
  complete input. It does not make arbitrary relational Malli predicates
  portable; use an engine-specific generator when values must be constructed
  dependently.

  Portable `:run-options` are `:test-cases` and `:seed`. The explicit
  `:target-mode :runtime` runs an external target without statically qualifying
  its source; the default is `:source-checked`. Optional
  `:law-coverage` sets backend-independent semantic-path requirements such as
  `:min-hypothesis-true`; coverage uses a separate generation-only run so
  shrinking cannot inflate its counts. Opaque
  `:backend-options` are forwarded to the selected runner. The returned Writ
  envelope has a common verdict and per-law summaries plus `:backend-report`
  for runner-specific replay and diagnostics. A generated pass is evidence,
  not proof."
  [spec-ns opts]
  (checked-options opts)
  (when-not (symbol? spec-ns)
    (usage! :invalid-spec {:spec spec-ns}))
  (let [target-mode (or (:target-mode opts) :source-checked)
        plan (spec/law-execution-plan
              spec-ns (select-keys opts [:target :laws :target-mode]))
        _ (checked-law-coverage plan (:law-coverage opts))
        compiled (prepare-derived-domains
                  plan (checked-domains plan (:domains opts)))
        result (case (:backend opts)
                 :test-check (test-check-laws plan compiled opts)
                 :hegel (hegel-laws spec-ns compiled opts))]
    (merge {:writ/generated format-version
            :backend (:backend opts)
            :evidence :generated
            :spec spec-ns
            :target (:target plan)
            :laws (:laws opts)
            :provenance {:domains (domain-provenance compiled)
                         :target-mode target-mode
                         :target-source-checked?
                         (= :source-checked target-mode)}}
           result)))

(defn check-laws!
  "`check-laws`, throwing with the Writ-owned report when a law fails."
  [spec-ns opts]
  (let [report (check-laws spec-ns opts)]
    (if (:ok report)
      report
      (throw (ex-info "generated Writ law check failed"
                      {:writ/error :generated-law-check-failed
                       :report report})))))
