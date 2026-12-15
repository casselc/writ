(ns writ.spec.explorer
  "Ephemeral, Writ-owned execution plans for external state-graph explorers.

  Plans keep descriptor data and executable semantics separate: the descriptor
  remains portable data, while callbacks in a plan use Writ's real refinement
  and target-resolution machinery."
  (:require [writ.arity :as arity]
            [writ.spec.descriptors :as descriptors]
            [writ.spec.fit :as fit]
            [writ.spec.graph :as graph]
            [writ.spec.laws :as laws]
            [writ.spec.prop :as prop]
            [writ.spec.surface :as surface]))

(def ^:private plan-version 1)

(defn- usage! [reason data]
  (throw (ex-info "cannot build Writ state-graph explorer plan"
                  (assoc data :type ::invalid-plan
                         :writ/usage-error? true
                         :reason reason))))

(defn- checked-opts [opts]
  (when-not (map? opts)
    (usage! :invalid-options {:options opts}))
  (when-let [unknown (seq (remove #{:graph :target} (keys opts)))]
    (usage! :unknown-options {:options (vec (sort-by pr-str unknown))}))
  (when (and (contains? opts :graph) (not (symbol? (:graph opts))))
    (usage! :invalid-graph {:graph (:graph opts)}))
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (usage! :invalid-target {:target (:target opts)}))
  opts)

(defn- select-graph [descriptor graph-id]
  (let [graphs (filterv #(= :type-state (:kind %)) (:graphs descriptor))
        matches (if graph-id (filterv #(= graph-id (:id %)) graphs) graphs)]
    (when-not (= 1 (count matches))
      (usage! (if (empty? matches) :graph-not-found :ambiguous-graph)
              {:graph graph-id :matches (mapv :id matches)}))
    (first matches)))

(defn- operation-name [f]
  (or (first (arity/split-name f)) f))

(defn- supported-graph! [g]
  (when-not (= :adapter-required (:execution g))
    (usage! :unsupported-execution {:execution (:execution g)}))
  (when-not (= #{:declarative} (:capabilities g))
    (usage! :unsupported-capabilities {:capabilities (:capabilities g)}))
  (when (seq (:features g))
    (usage! :unsupported-features {:features (:features g)}))
  (when (seq (:invariants g))
    (usage! :unsupported-invariants {:invariants (mapv :id (:invariants g))}))
  (when-not (and (vector? (:start g)) (= 2 (count (:start g))))
    (usage! :unsupported-start {:start (:start g)}))
  (when-not (seq (:rules g))
    (usage! :no-rules {:graph (:id g)}))
  (doseq [{:keys [operation] :as rule} (:rules g)]
    (when-not (and (= :target (:kind operation))
                   (= 1 (:arity operation))
                   (zero? (:state-position operation))
                   (empty? (:arguments operation)))
      (usage! :unsupported-operation
              {:rule (:id rule) :operation operation})))
  g)

(defn- load-target! [target]
  (try (require target) (the-ns target)
       (catch Throwable error
         (throw (ex-info "cannot load Writ explorer target"
                         {:type ::invalid-plan
                          :writ/usage-error? true
                          :reason :target-unavailable
                          :target target}
                         error)))))

(defn- resolve-operation! [target-ns target name]
  (let [operation (ns-resolve target-ns name)]
    (when-not (and (var? operation) (ifn? @operation))
      (usage! :operation-unavailable {:target target :operation name}))
    operation))

(defn- conforms? [tenv type value]
  (try (boolean (prop/conforms? type value tenv))
       (catch Throwable _ false)))

(defn- state-matches [state-types tenv value]
  (mapv first (filter (fn [[_ type]] (conforms? tenv type value)) state-types)))

(defn- qualified-evaluator [spec-ns target]
  (let [publics (set (keys (ns-publics (the-ns target))))
        interns (set (keys (ns-interns (the-ns spec-ns))))]
    (fn [form]
      (laws/eval-in spec-ns
                    (laws/qualify form #{} publics interns target spec-ns)))))

(defn- initial-state! [spec-ns target tenv state-types [state form]]
  (when-not (contains? (into #{} (map first) state-types) state)
    (usage! :unknown-initial-state {:state state}))
  (let [value (try ((qualified-evaluator spec-ns target) form)
                   (catch Throwable error
                     (throw (ex-info "Writ explorer start expression threw"
                                     {:type ::invalid-plan
                                      :writ/usage-error? true
                                      :reason :initial-evaluation-failed
                                      :state state}
                                     error))))]
    (when-not (conforms? tenv (get (into {} state-types) state) value)
      (usage! :invalid-initial-value {:state state :value value}))
    {:state state :value value}))

(defn- apply-operation
  [state-types tenv operation allowed rule-id {:keys [state value] :as current}]
  (when-not (and (map? current) (= #{:state :value} (set (keys current))))
    (usage! :invalid-current {:rule rule-id}))
  (let [types (into {} state-types)]
    (when-not (contains? types state)
      (usage! :unknown-current-state {:rule rule-id :state state}))
    (when-not (contains? allowed state)
      (usage! :operation-not-eligible {:rule rule-id :state state}))
    (when-not (conforms? tenv (get types state) value)
      (usage! :current-value-outside-state {:rule rule-id :state state :value value}))
    (let [actual (try (operation value)
                      (catch Throwable error
                        (throw (ex-info "Writ explorer target operation threw"
                                        {:type ::target-threw
                                         :writ/error :target-threw
                                         :rule rule-id
                                         :from state}
                                        error))))
          matches (state-matches state-types tenv actual)
          allowed-states (get allowed state)
          landing (first (filter (set matches) allowed-states))]
      (if landing
        {:state landing :value actual}
        (throw (ex-info "Writ state-graph transition has an invalid landing"
                        {:type ::invalid-landing
                         :writ/error :invalid-landing
                         :reason (if (seq matches) :disallowed-state :unclassified-value)
                         :rule rule-id
                         :from state
                         :allowed allowed-states
                         :matching-states matches
                         :actual actual}))))))

(defn state-graph-explorer-plan
  "Build an ephemeral execution plan for one declarative type-state graph.

  Version 1 intentionally accepts only unary target operations whose state is
  their sole argument, with a concrete start and no guards, cases, frames,
  actors, model, projections, extra arguments, or invariants.  Writ evaluates
  the start and owns target invocation and landing classification; consumers
  must not evaluate source forms from the accompanying descriptor."
  ([spec-ns] (state-graph-explorer-plan spec-ns {}))
  ([spec-ns opts]
   (checked-opts opts)
   (when-not (symbol? spec-ns)
     (usage! :invalid-spec {:spec spec-ns}))
   (let [descriptor (descriptors/graph-descriptors
                     spec-ns (select-keys opts [:target]))
         graph-data (supported-graph! (select-graph descriptor (:graph opts)))
         entry (get @surface/registry spec-ns)
         [_ graph-data-internal :as graph-entry]
         (first (filter #(= (:id graph-data) (first %)) (:graphs entry)))
         target (:target descriptor)
         state-types (vec (:states graph-data-internal))
         internal-edges (vec (graph/graph-edges graph-entry))
         edges-by-operation (group-by (comp operation-name :f) internal-edges)
         rules-by-operation (group-by #(get-in % [:operation :name]) (:rules graph-data))]
     (when-not graph-entry
       (usage! :graph-not-found {:graph (:id graph-data)}))
     (when-not (= (set (keys rules-by-operation)) (set (keys edges-by-operation)))
       (usage! :descriptor-mismatch {:graph (:id graph-data)}))
     ;; Everything above is declarative validation. Resolution and evaluation
     ;; begin only after the complete graph shape is known to be supported.
     (let [target-ns (load-target! target)
           resolved-rules
           (mapv
            (fn [[name edges]]
              (let [declarations (get rules-by-operation name)
                    operation-map (:operation (first declarations))
                    _ (when-not (every? #(= operation-map (:operation %)) declarations)
                        (usage! :inconsistent-operation {:operation name}))
                    allowed (reduce (fn [m {:keys [from tos]}]
                                      (update m from (fnil into []) tos))
                                    {} edges)
                    allowed (into {} (map (fn [[state states]]
                                            [state (vec (distinct states))])) allowed)
                    rule-id (str name)
                    operation (resolve-operation! target-ns target name)]
                {:id rule-id
                 :operation operation-map
                 :from (set (keys allowed))
                 :resolved operation
                 :allowed allowed}))
            (sort-by (comp str key) edges-by-operation))
           ids (mapv :id resolved-rules)
           _ (when-not (= (count ids) (count (distinct ids)))
               (usage! :duplicate-rule-ids {:rules ids}))
           runtime-entry (assoc entry :target target)
           tenv (fit/type-env-of runtime-entry spec-ns)
           initial (initial-state! spec-ns target tenv state-types (:start graph-data))
           rules (mapv (fn [{:keys [resolved allowed] :as rule}]
                         (-> rule
                             (dissoc :resolved :allowed)
                             (assoc :apply! (partial apply-operation state-types tenv
                                                     resolved allowed (:id rule)))))
                       resolved-rules)]
       {:writ/state-graph-explorer-plan plan-version
        :descriptor descriptor
        :graph (:id graph-data)
        :initial initial
        :max-steps (get-in graph-data [:testing :depth])
        :states (set (map first state-types))
        :rules rules}))))
