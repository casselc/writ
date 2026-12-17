(ns writ.hegel
  "Optional generated state-graph exploration through jolt-hegel.

  This namespace has no compile-time Hegel dependency. `explore` resolves the
  integration only when called, so ordinary Writ checks do not load Hegel or
  its native engine."
  (:require [writ.spec.behaviour-execution :as behaviour-execution]
            [writ.spec.check :as check]
            [writ.spec.descriptors :as descriptors]
            [writ.spec.explorer :as explorer]))

(def ^:private format-version 1)

(defn- usage! [reason data]
  (throw (ex-info "cannot explore Writ graph with jolt-hegel"
                  (assoc data :type ::invalid-exploration
                         :writ/usage-error? true
                         :reason reason))))

(defn- check-operations! [opts]
  (when (contains? opts :operations)
    (let [operations (:operations opts)]
      (when-not (and (vector? operations) (seq operations)
                     (every? symbol? operations))
        (usage! :invalid-operations {:operations operations}))
      (when-not (= (count operations) (count (distinct operations)))
        (usage! :duplicate-operations {:operations operations})))))

(defn- check-argument-generators! [opts]
  (when (contains? opts :argument-generators)
    (let [generators (:argument-generators opts)]
      (when-not (and (map? generators)
                     (every? symbol? (keys generators))
                     (every? vector? (vals generators)))
        (usage! :invalid-argument-generators
                {:argument-generators generators})))))

(defn- checked-opts [opts]
  (when-not (map? opts)
    (usage! :invalid-options {:options opts}))
  (when-let [unknown (seq (remove #{:graph :kind :target :operations
                                    :argument-generators :run-options
                                    :journal-options :coverage?}
                                  (keys opts)))]
    (usage! :unknown-options {:options (vec (sort-by pr-str unknown))}))
  (when (and (contains? opts :graph) (not (symbol? (:graph opts))))
    (usage! :invalid-graph {:graph (:graph opts)}))
  (when (and (contains? opts :kind)
             (not (contains? #{:type-state :value-state} (:kind opts))))
    (usage! :invalid-kind {:kind (:kind opts)}))
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (usage! :invalid-target {:target (:target opts)}))
  (check-operations! opts)
  (check-argument-generators! opts)
  (when-not (map? (get opts :run-options {}))
    (usage! :invalid-run-options {}))
  (when-not (map? (get opts :journal-options {}))
    (usage! :invalid-journal-options {}))
  (when-not (or (nil? (:coverage? opts)) (boolean? (:coverage? opts)))
    (usage! :invalid-coverage-option {:coverage? (:coverage? opts)}))
  opts)

(defn- resolve-capabilities [capabilities]
  (let [symbols (mapv second capabilities)
        resolved
        (try
          (mapv requiring-resolve symbols)
          (catch java.io.FileNotFoundException error
            (throw (ex-info "jolt-hegel is unavailable"
                            {:type ::integration-unavailable
                             :writ/usage-error? true
                             :writ/error :integration-unavailable
                             :integration :jolt-hegel
                             :reason :hegel-unavailable}
                            error)))
          (catch Throwable error
            (throw (ex-info "jolt-hegel failed to load"
                            {:type ::integration-load-failed
                             :writ/usage-error? true
                             :writ/error :integration-load-failed
                             :integration :jolt-hegel
                             :reason :hegel-load-failed}
                            error))))
        missing (mapv first (filter (comp not ifn? second)
                                    (map vector symbols resolved)))]
    (when (seq missing)
      (usage! :incompatible-hegel
              {:integration :jolt-hegel :missing-capabilities missing}))
    (zipmap (map first capabilities) resolved)))

(defn- resolve-backend []
  (resolve-capabilities
   [[:compile 'hegel.writ/type-state-machine]
    [:compile-value 'hegel.writ/value-state-machine]
    [:run-test! 'hegel.core/run-test!]
    [:journal-run! 'hegel.stateful.journal/run!]]))

(defn- resolve-law-backend []
  (resolve-capabilities
   [[:compile-laws 'hegel.writ/law-properties]
    [:law-coverage 'hegel.writ/law-coverage]
    [:run-test! 'hegel.core/run-test!]]))

(defn- resolve-behaviour-backend []
  (resolve-capabilities
   [[:compile-behaviour 'hegel.writ/behavior-property]
    [:run-test! 'hegel.core/run-test!]]))

(defn- select-graph [descriptor graph-id kind]
  (let [matches (filterv #(and (or (nil? graph-id) (= graph-id (:id %)))
                               (or (nil? kind) (= kind (:kind %))))
                         (:graphs descriptor))]
    (when-not (= 1 (count matches))
      (usage! (if (empty? matches) :graph-not-found :ambiguous-graph)
              {:graph graph-id :matches (mapv :id matches)}))
    (first matches)))

(defn- checked-graph-kind [graph opts]
  (let [kind (case (:kind graph)
               :type-state :type-state
               :value-state :value-state
               (usage! :unsupported-graph-kind
                       {:graph (:id graph) :kind (:kind graph)}))]
    (when (and (= :value-state kind) (contains? opts :operations))
      (usage! :unsupported-operation-selection
              {:graph (:id graph) :kind kind}))
    (when (and (= :value-state kind)
               (contains? opts :argument-generators))
      (usage! :unsupported-argument-generators
              {:graph (:id graph) :kind kind}))
    kind))

(defn- resolve-operation [{:keys [target name] :as operation}]
  (when-not (and (symbol? target) (symbol? name))
    (usage! :invalid-operation {:operation operation}))
  (let [target-ns (try (require target) (the-ns target)
                       (catch Throwable error
                         (throw (ex-info "cannot load Writ exploration target"
                                         {:type ::invalid-exploration
                                          :writ/usage-error? true
                                          :reason :target-unavailable
                                          :target target}
                                         error))))
        resolved (ns-resolve target-ns name)]
    (when-not (and (var? resolved) (ifn? @resolved))
      (usage! :operation-unavailable {:target target :operation name}))
    resolved))

(defn- default-coverage [compiled]
  {:rules (into {}
                (map (fn [{:keys [name]}]
                       [name {:min-applied 1 :min-applied-cases 1}]))
                (get-in compiled [:machine :rules]))})

(defn- effective-run-options [graph compiled opts]
  (let [runs (get-in graph [:testing :runs])
        defaults (cond-> (:run-options compiled)
                   (and (integer? runs) (pos? runs)) (assoc :test-cases runs))
        requested (:run-options opts)
        with-coverage
        (if (and (not= false (:coverage? opts))
                 (not (contains? requested :stateful-coverage)))
          (assoc requested :stateful-coverage (default-coverage compiled))
          requested)]
    ;; Writ supplies graph defaults; an explicit Hegel option may deliberately
    ;; tune the generated exploration without changing Writ's own graph check.
    (merge defaults with-coverage)))

(defn- compile-exploration
  [spec-ns descriptor graph kind opts {:keys [compile compile-value]}]
  (case kind
    :type-state
    (let [plan (explorer/state-graph-explorer-plan
                spec-ns (cond-> {:graph (:id graph)
                                 :target (:target descriptor)}
                          (contains? opts :operations)
                          (assoc :operations (:operations opts))))]
      (if (contains? opts :argument-generators)
        (compile plan {:argument-generators (:argument-generators opts)})
        (compile plan)))
    :value-state
    (compile-value descriptor {:graph (:id graph)
                               :resolve-operation resolve-operation})
    (usage! :unsupported-graph-kind {:kind kind})))

(defn- exploration-report [spec-ns descriptor graph compiled result]
  {:writ/hegel format-version
   :ok (boolean (:passed? result))
   :status (:status result)
   :evidence :generated
   :spec spec-ns
   :target (:target descriptor)
   :graph (:id graph)
   :kind (:kind graph)
   :provenance (:provenance compiled)
   :result result})

(defn explore
  "Explore one supported Writ type-state or value-state graph with jolt-hegel.

  Options are `:graph`, `:kind` (`:type-state` or `:value-state`), `:target`,
  type-state `:operations`, opaque Hegel generators under
  `:argument-generators` keyed by operation symbol, Hegel `:run-options`,
  journal options under `:journal-options`, and `:coverage?` (default true).
  Writ supplies a default
  obligation requiring at least one application in at least one case for every
  grouped operation unless the caller supplies `:stateful-coverage` or disables
  it.

  Returns a Writ-owned envelope containing the unmodified Hegel result and
  generated-evidence provenance. The ephemeral callbacks are never returned."
  ([spec-ns] (explore spec-ns {}))
  ([spec-ns opts]
   (checked-opts opts)
   (when-not (symbol? spec-ns)
     (usage! :invalid-spec {:spec spec-ns}))
   (let [descriptor (descriptors/graph-descriptors
                     spec-ns (select-keys opts [:target]))
         graph (select-graph descriptor (:graph opts) (:kind opts))
         kind (checked-graph-kind graph opts)
         ;; Resolve the optional backend before Writ evaluates a type-state
         ;; start form or resolves executable target Vars for the plan.
         {:keys [run-test! journal-run!] :as backend} (resolve-backend)
         compiled (compile-exploration spec-ns descriptor graph kind opts backend)
         run-options (effective-run-options graph compiled opts)
         result (run-test! run-options
                           (fn [_]
                             (journal-run! (get opts :journal-options {})
                                           (:machine compiled))))]
     (exploration-report spec-ns descriptor graph compiled result))))

(defn explore!
  "`explore`, throwing with the Writ-owned report when exploration fails."
  ([spec-ns] (explore! spec-ns {}))
  ([spec-ns opts]
   (let [report (explore spec-ns opts)]
     (if (:ok report)
       report
       (throw (ex-info "jolt-hegel exploration failed"
                       {:writ/error :hegel-exploration-failed
                        :report report}))))))

;; --- generated law checking -------------------------------------------------

(defn- checked-law-opts [opts]
  (when-not (map? opts)
    (usage! :invalid-options {:options opts}))
  (when-let [unknown (seq (remove #{:target :target-mode :laws :input-generators
                                    :binding-generators
                                    :law-coverage :run-options}
                                  (keys opts)))]
    (usage! :unknown-options {:options (vec (sort-by pr-str unknown))}))
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (usage! :invalid-target {:target (:target opts)}))
  (when-not (contains? #{nil :source-checked :runtime} (:target-mode opts))
    (usage! :invalid-target-mode
            {:target-mode (:target-mode opts)
             :supported [:runtime :source-checked]}))
  (let [laws (:laws opts)]
    (when-not (and (vector? laws) (seq laws) (every? symbol? laws))
      (usage! :invalid-laws {:laws laws}))
    (when-not (= (count laws) (count (distinct laws)))
      (usage! :duplicate-laws {:laws laws})))
  (when (and (contains? opts :input-generators)
             (not (map? (:input-generators opts))))
    (usage! :invalid-input-generators {}))
  (when (and (contains? opts :binding-generators)
             (not (map? (:binding-generators opts))))
    (usage! :invalid-binding-generators {}))
  (when (contains? opts :law-coverage)
    (let [coverage (:law-coverage opts)
          selected (set (:laws opts))]
      (when-not (map? coverage)
        (usage! :invalid-law-coverage {}))
      (when-let [unknown (seq (remove selected (keys coverage)))]
        (usage! :unknown-law-coverage
                {:laws (vec (sort-by str unknown))}))
      (when-not (every? map? (vals coverage))
        (usage! :invalid-law-coverage {}))))
  (when-not (map? (get opts :run-options {}))
    (usage! :invalid-run-options {}))
  opts)

(defn- law-run-options [spec-ns law opts]
  (cond-> (get opts :run-options {})
    (not (contains? (get opts :run-options {}) :name))
    (assoc :name (str spec-ns "/" law))))

(defn- law-coverage-run-options [spec-ns law opts]
  (let [normal (law-run-options spec-ns law opts)]
    (assoc (dissoc normal :coverage)
           :name (str (:name normal) "/coverage")
           :phases [:generate]
           :observations? true)))

(defn- run-law [{:keys [run-test! law-coverage]} spec-ns opts
                {:keys [law property] :as compiled-law}]
  (let [result (run-test! (law-run-options spec-ns law opts) property)
        requirements (get (:law-coverage opts) law)
        coverage-result (when requirements
                          (run-test! (law-coverage-run-options spec-ns law opts)
                                     property))
        coverage (when requirements
                   (assoc (law-coverage compiled-law coverage-result requirements)
                          :result coverage-result))
        ok (and (:passed? result)
                (or (nil? coverage)
                    (and (get-in coverage [:result :passed?])
                         (:passed? coverage))))]
    (cond-> {:law law
             :ok (boolean ok)
             :status (if ok (:status result) :failed)
             :result result}
      coverage (assoc :law-coverage coverage))))

(defn check-laws
  "Check selected Writ universal laws with jolt-hegel generation and shrinking.

  `:laws` is a non-empty vector of exact Writ law names.
  Hegel derives generators for Writ's portable scalar and structural binder
  types. Assumed functions execute as their real implementations; their
  contracts are not independently qualified by this generated run, so retain
  the ordinary Writ check. Optional
  `:input-generators` entries override individual laws with one opaque Hegel
  generator producing the complete vector of quantified binding values.
  Whole-input overrides can correlate values and shrink the binding environment
  together. `:binding-generators` sparsely override named bindings while Hegel
  derives the remaining portable types. `:target` selects an alternate implementation and `:run-options`
  are applied to every independent Hegel run. `:target-mode :runtime`
  explicitly skips static source qualification for an external target; the
  default is `:source-checked`. Optional `:law-coverage` maps a
  selected law to non-vacuity requirements such as `:min-hypothesis-true` and
  `:min-hypothesis-false`. Each requested law receives a separate confirmed
  generation-only observations run; its ordinary run retains Hegel's normal
  shrinking and replay behavior.

  Writ qualifies and evaluates the original registered proposition; Hegel owns
  only generation, shrinking and replay. The result is generated evidence, not
  proof, and contains no execution-plan callbacks or generator objects."
  [spec-ns opts]
  (checked-law-opts opts)
  (when-not (symbol? spec-ns)
    (usage! :invalid-spec {:spec spec-ns}))
  (let [target-mode (or (:target-mode opts) :source-checked)
        plan (check/law-execution-plan
              spec-ns (select-keys opts [:target :laws :target-mode]))
        {:keys [compile-laws] :as backend} (resolve-law-backend)
        compiled (compile-laws plan
                               (select-keys opts
                                            [:input-generators
                                             :binding-generators]))
        runs (mapv #(run-law backend spec-ns opts %) (:properties compiled))
        ok (every? :ok runs)]
    {:writ/hegel format-version
     :ok ok
     :status (if ok :passed :failed)
     :evidence :generated
     :spec spec-ns
     :target (:target plan)
     :laws (:laws opts)
     :provenance (assoc (:provenance compiled)
                        :target-mode target-mode
                        :target-source-checked?
                        (= :source-checked target-mode))
     :runs runs}))

(defn check-laws!
  "`check-laws`, throwing with the Writ-owned report when a law fails."
  [spec-ns opts]
  (let [report (check-laws spec-ns opts)]
    (if (:ok report)
      report
      (throw (ex-info "jolt-hegel Writ law check failed"
                      {:writ/error :hegel-law-check-failed
                       :report report})))))

;; --- generated behaviour checking -----------------------------------------

(defn- checked-behaviour-opts [opts]
  (when-not (map? opts)
    (usage! :invalid-options {:options opts}))
  (when-let [unknown (seq (remove #{:target :input-generator :setup :execute
                                    :teardown :run-options}
                                  (keys opts)))]
    (usage! :unknown-options {:options (vec (sort-by pr-str unknown))}))
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (usage! :invalid-target {:target (:target opts)}))
  (doseq [key [:setup :execute :teardown]
          :when (contains? opts key)]
    (when-not (fn? (get opts key))
      (usage! :invalid-callback {:callback key})))
  (when-not (fn? (:execute opts))
    (usage! :missing-execute {}))
  (when-not (map? (get opts :run-options {}))
    (usage! :invalid-run-options {}))
  opts)

(defn check-behavior
  "Generate inputs, execute a real implementation, and check its Writ runs.

  `:execute` receives `[fixture input]` and returns a complete `writ.trace`.
  Optional `:setup` and `:teardown` bracket every generated candidate and every
  shrink replay. Common Writ input shapes are derived automatically; an opaque
  Hegel `:input-generator` can replace that derivation. `:run-options` are
  ordinary Hegel options and `:target` selects an alternate implementation.

  Writ owns run conformance; effectful source-replay limitations remain visible
  as `:unchecked` evidence in a failure verdict or direct plan result. Hegel owns
  generation, shrinking, replay, and lifecycle. The report is generated
  evidence, not a proof."
  [spec-ns opts]
  (checked-behaviour-opts opts)
  (when-not (symbol? spec-ns)
    (usage! :invalid-spec {:spec spec-ns}))
  (let [{:keys [compile-behaviour run-test!]} (resolve-behaviour-backend)
        plan (behaviour-execution/behaviour-execution-plan
              spec-ns (select-keys opts [:target]))
        compiled (compile-behaviour
                  plan (select-keys opts [:input-generator :setup :execute
                                          :teardown]))
        requested (get opts :run-options {})
        run-options (cond-> requested
                      (not (contains? requested :name))
                      (assoc :name (str spec-ns "/" (get-in plan [:graph :id]))))
        result (run-test! run-options (:property compiled))
        ok (boolean (:passed? result))]
    {:writ/hegel format-version
     :ok ok
     :status (if ok (:status result) :failed)
     :evidence :generated
     :spec spec-ns
     :target (:target plan)
     :graph (get-in plan [:graph :id])
     :kind :behaviour
     :provenance (:provenance compiled)
     :result result}))

(defn check-behavior!
  "`check-behavior`, throwing with the Writ-owned report on failure."
  [spec-ns opts]
  (let [report (check-behavior spec-ns opts)]
    (if (:ok report)
      report
      (throw (ex-info "jolt-hegel Writ behaviour check failed"
                      {:writ/error :hegel-behaviour-check-failed
                       :report report})))))
