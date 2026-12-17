(ns writ.generated
  "Run Writ laws from caller-owned value domains.

  Writ remains authoritative for the law and its binding types. A domain
  descriptor selects how each quantified binding is generated; the backend
  owns generation and shrinking. Malli support is optional and resolved only
  when requested."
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

(defn- checked-domains [plan domains]
  (let [law-ids (mapv :id (:laws plan))
        expected-laws (set law-ids)
        actual-laws (set (keys domains))]
    (when-not (= expected-laws actual-laws)
      (usage! :domain-law-mismatch
              {:missing (vec (sort-by str (remove actual-laws expected-laws)))
               :unknown (vec (sort-by str (remove expected-laws actual-laws)))}))
    (into {}
          (map
           (fn [{:keys [id bindings]}]
             (let [provided (get domains id)
                   expected (mapv :name bindings)
                   expected-set (set expected)]
               (when-not (map? provided)
                 (usage! :invalid-law-domains {:law id :domains provided}))
               [id
                (if (= #{:malli} (set (keys provided)))
                  {:shape :binding-map
                   :bindings expected
                   :kind :malli
                   :schema (:malli provided)}
                  (do
                    (let [actual-set (set (keys provided))]
                      (when-not (= expected-set actual-set)
                        (usage! :domain-binding-mismatch
                                {:law id
                                 :missing (vec (sort-by str
                                                        (remove actual-set expected-set)))
                                 :unknown (vec (sort-by str
                                                        (remove expected-set actual-set)))})))
                    {:shape :bindings
                     :bindings expected
                     :domains
                     (mapv
                      (fn [binding]
                        (let [descriptor (get provided binding)]
                          (when-not (and (map? descriptor)
                                         (= #{:malli} (set (keys descriptor))))
                            (usage! :invalid-domain
                                    {:law id :binding binding
                                     :domain descriptor
                                     :supported [:malli]}))
                          {:binding binding
                           :kind :malli
                           :schema (:malli descriptor)}))
                      expected)}))])))
          (:laws plan))))

(defn- domain-provenance [compiled]
  (into (sorted-map)
        (map (fn [[law domain]]
               [law
                (if (= :binding-map (:shape domain))
                  (select-keys domain [:shape :kind :bindings])
                  (mapv #(select-keys % [:binding :kind])
                        (:domains domain)))]))
        compiled))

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

(defn- schema-verdict [validate domain input]
  (if (= :binding-map (:shape domain))
    {:valid? (boolean (validate (:schema domain) input))
     :shape :binding-map}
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

(defn- test-check-input [law domain generator]
  (if (= :binding-map (:shape domain))
    {:generators
     [(gen/fmap #(checked-binding-values law (:bindings domain) %)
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
        (test-check-input (:id plan-law) domain generator)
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
         {:input input
          :schema (schema-verdict validate domain input)
          :writ-verdict ((:evaluate! plan-law) values)})))))

(defn- test-check-laws [plan compiled opts]
  (let [capabilities (test-check-malli-capabilities)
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
        (map (fn [[law domain]]
               [law
                (if (= :binding-map (:shape domain))
                  (fmap #(checked-binding-values law (:bindings domain) %)
                        (generator (:schema domain)))
                  (tuple* (mapv #(generator (:schema %))
                                (:domains domain))))]))
        compiled))

(defn- hegel-failure [run domain validate]
  (let [result (:result run)
        failure (or (first (:failures result)) (first (:final result)))
        data (some-> failure :exception ex-data)
        input (:input data)]
    (when failure
      {:input input
       :schema (schema-verdict validate domain input)
       :reproduced? (:reproduced? failure)
       :origin (:hegel/origin data)})))

(defn- hegel-laws [spec-ns compiled opts]
  (let [binding-map? (some #(= :binding-map (:shape %)) (vals compiled))
        {:keys [validate] :as capabilities}
        (hegel-malli-capabilities binding-map?)
        input-generators (hegel-input-generators compiled capabilities)
        backend-report
        (hegel/check-laws
         spec-ns
         (cond-> {:laws (:laws opts)
                  :input-generators input-generators
                  :run-options (merge (:run-options opts)
                                      (:backend-options opts))}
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
  "Check selected Writ laws using caller-owned Malli domains.

  `:backend` is `:test-check` or `:hegel`. `:domains` maps every selected law
  either to every quantified binding:

    {'roundtrips {'user {:malli User}}}

  or to one Malli schema for the complete symbol-keyed binding map:

    {'ordered {:malli [:map
                       ['lower :int]
                       ['upper :int]]}}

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
        compiled (checked-domains plan (:domains opts))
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
