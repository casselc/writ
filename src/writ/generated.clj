(ns writ.generated
  "Run Writ laws from caller-owned value domains.

  Writ remains authoritative for the law and its binding types. A domain
  descriptor selects how each quantified binding is generated; the backend
  owns generation and shrinking. Malli support is optional and resolved only
  when requested."
  (:require [clojure.test.check :as tc]
            [clojure.test.check.properties :as prop]
            [writ.hegel :as hegel]
            [writ.spec :as spec]))

(def ^:private format-version 1)
(def ^:private backends #{:test-check :hegel})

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

(defn- checked-options [opts]
  (when-not (map? opts)
    (usage! :invalid-options {:options opts}))
  (when-let [unknown (seq (remove #{:backend :target :laws :domains
                                    :run-options :backend-options}
                                  (keys opts)))]
    (usage! :unknown-options {:options (vec (sort-by pr-str unknown))}))
  (when-not (contains? backends (:backend opts))
    (usage! :invalid-backend {:backend (:backend opts)
                              :supported (vec (sort backends))}))
  (when-not (and (vector? (:laws opts))
                 (seq (:laws opts))
                 (every? symbol? (:laws opts)))
    (usage! :invalid-laws {:laws (:laws opts)}))
  (when-not (= (count (:laws opts)) (count (distinct (:laws opts))))
    (usage! :duplicate-laws {:laws (:laws opts)}))
  (when-not (map? (:domains opts))
    (usage! :invalid-domains {:domains (:domains opts)}))
  (when-not (map? (get opts :run-options {}))
    (usage! :invalid-run-options {}))
  (when-not (map? (get opts :backend-options {}))
    (usage! :invalid-backend-options {}))
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (usage! :invalid-target {:target (:target opts)}))
  (let [run-options (get opts :run-options {})]
    (when-let [unknown (seq (remove #{:test-cases :seed} (keys run-options)))]
      (usage! :unknown-run-options
              {:options (vec (sort-by pr-str unknown))}))
    (when (and (contains? run-options :test-cases)
               (not (and (integer? (:test-cases run-options))
                         (pos? (:test-cases run-options)))))
      (usage! :invalid-test-cases {:test-cases (:test-cases run-options)}))
    (when (and (contains? run-options :seed)
               (not (integer? (:seed run-options))))
      (usage! :invalid-seed {:seed (:seed run-options)})))
  opts)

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
               (let [actual-set (set (keys provided))]
                 (when-not (= expected-set actual-set)
                   (usage! :domain-binding-mismatch
                           {:law id
                            :missing (vec (sort-by str
                                                   (remove actual-set expected-set)))
                            :unknown (vec (sort-by str
                                                   (remove expected-set actual-set)))})))
               [id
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
                 expected)])))
          (:laws plan))))

(defn- domain-provenance [compiled]
  (into (sorted-map)
        (map (fn [[law domains]]
               [law (mapv #(select-keys % [:binding :kind]) domains)]))
        compiled))

(defn- test-check-malli-capabilities []
  {:generator (resolve-symbol 'malli.generator/generator :malli)
   :validate (resolve-symbol 'malli.core/validate :malli)})

(defn- hegel-malli-capabilities []
  {:generator (resolve-symbol 'hegel.malli/generator :jolt-hegel)
   :tuple* (resolve-symbol 'hegel.generator/tuple* :jolt-hegel)
   :validate (resolve-symbol 'malli.core/validate :malli)})

(defn- schema-verdict [validate domains input]
  (let [bindings
        (into (sorted-map)
              (map (fn [{:keys [binding schema]}]
                     [binding (boolean (validate schema (get input binding)))]))
              domains)]
    {:valid? (every? true? (vals bindings))
     :bindings bindings}))

(defn- quick-check [test-cases property options]
  (apply tc/quick-check test-cases property (mapcat identity options)))

(defn- test-check-law [plan-law domains run-options backend-options capabilities]
  (let [{:keys [generator validate]} capabilities
        generators (mapv #(generator (:schema %)) domains)
        property (prop/for-all* generators
                   (fn [& values]
                     (not= :fail (:result ((:evaluate! plan-law)
                                           (vec values))))))
        test-cases (get run-options :test-cases 100)
        options (cond-> backend-options
                  (contains? run-options :seed)
                  (assoc :seed (:seed run-options)))
        result (quick-check test-cases property options)
        ok (true? (:pass? result))]
    (cond-> {:law (:id plan-law)
             :ok ok
             :status (if ok :passed :failed)
             :cases (:num-tests result)
             :seed (:seed result)}
      (not ok)
      (assoc
       :failure
       (let [values (vec (or (get-in result [:shrunk :smallest])
                             (:fail result)))
             input (zipmap (map :binding domains) values)]
         {:input input
          :schema (schema-verdict validate domains input)
          :writ-verdict ((:evaluate! plan-law) values)})))))

(defn- test-check-laws [plan compiled opts]
  (let [capabilities (test-check-malli-capabilities)
        runs (mapv (fn [plan-law]
                     (test-check-law plan-law
                                     (get compiled (:id plan-law))
                                     (:run-options opts)
                                     (:backend-options opts)
                                     capabilities))
                   (:laws plan))
        ok (every? :ok runs)]
    {:ok ok
     :status (if ok :passed :failed)
     :runs runs
     :backend-report {:results runs}}))

(defn- hegel-input-generators [compiled {:keys [generator tuple*]}]
    (into {}
          (map (fn [[law domains]]
                 [law (tuple* (mapv #(generator (:schema %)) domains))]))
          compiled))

(defn- hegel-failure [run domains validate]
  (let [result (:result run)
        failure (or (first (:failures result)) (first (:final result)))
        data (some-> failure :exception ex-data)
        input (:input data)]
    (when failure
      {:input input
       :schema (schema-verdict validate domains input)
       :reproduced? (:reproduced? failure)
       :origin (:hegel/origin data)})))

(defn- hegel-laws [spec-ns plan compiled opts]
  (let [{:keys [validate] :as capabilities} (hegel-malli-capabilities)
        input-generators (hegel-input-generators compiled capabilities)
        backend-report
        (hegel/check-laws
         spec-ns
         (cond-> {:laws (:laws opts)
                  :input-generators input-generators
                  :run-options (merge (:run-options opts)
                                      (:backend-options opts))}
           (contains? opts :target) (assoc :target (:target opts))))
        runs (mapv (fn [run]
                     (let [failure (hegel-failure
                                    run (get compiled (:law run)) validate)]
                       (cond-> {:law (:law run)
                                :ok (:ok run)
                                :status (:status run)
                                :seed (get-in run [:result :seed])}
                         failure (assoc :failure failure))))
                   (:runs backend-report))]
    {:ok (:ok backend-report)
     :status (:status backend-report)
     :runs runs
     :backend-report backend-report}))

(defn check-laws
  "Check selected Writ laws using caller-owned Malli domains.

  `:backend` is `:test-check` or `:hegel`. `:domains` maps every selected law
  to every quantified binding, for example:

    {'roundtrips {'user {:malli User}}}

  Portable `:run-options` are `:test-cases` and `:seed`; opaque
  `:backend-options` are forwarded to the selected runner. The returned Writ
  envelope has a common verdict and per-law summaries plus `:backend-report`
  for runner-specific replay and diagnostics. A generated pass is evidence,
  not proof."
  [spec-ns opts]
  (checked-options opts)
  (when-not (symbol? spec-ns)
    (usage! :invalid-spec {:spec spec-ns}))
  (let [plan (spec/law-execution-plan
              spec-ns (select-keys opts [:target :laws]))
        compiled (checked-domains plan (:domains opts))
        result (case (:backend opts)
                 :test-check (test-check-laws plan compiled opts)
                 :hegel (hegel-laws spec-ns plan compiled opts))]
    (merge {:writ/generated format-version
            :backend (:backend opts)
            :evidence :generated
            :spec spec-ns
            :target (:target plan)
            :laws (:laws opts)
            :provenance {:domains (domain-provenance compiled)}}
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
