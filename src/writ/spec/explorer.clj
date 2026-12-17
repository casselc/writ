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
(def ^:private selected-plan-version 2)
(def ^:private generated-arguments-plan-version 3)

(defn- usage! [reason data]
  (throw (ex-info "cannot build Writ state-graph explorer plan"
                  (assoc data :type ::invalid-plan
                         :writ/usage-error? true
                         :reason reason))))

(defn- checked-opts [opts]
  (when-not (map? opts)
    (usage! :invalid-options {:options opts}))
  (when-let [unknown (seq (remove #{:graph :target :operations} (keys opts)))]
    (usage! :unknown-options {:options (vec (sort-by pr-str unknown))}))
  (when (and (contains? opts :graph) (not (symbol? (:graph opts))))
    (usage! :invalid-graph {:graph (:graph opts)}))
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (usage! :invalid-target {:target (:target opts)}))
  (when (contains? opts :operations)
    (let [operations (:operations opts)]
      (when-not (and (vector? operations) (seq operations)
                     (every? symbol? operations))
        (usage! :invalid-operations {:operations operations}))
      (when-not (= (count operations) (count (distinct operations)))
        (usage! :duplicate-operations {:operations operations}))))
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

(defn- supported-operation! [{:keys [operation] :as rule}]
  (when-not (= #{:id :from :operation :targets} (set (keys rule)))
    (usage! :unsupported-rule-semantics
            {:rule (:id rule)
             :operation (:name operation)
             :fields (vec (sort-by pr-str
                                   (remove #{:id :from :operation :targets}
                                           (keys rule))))}))
  (let [{:keys [kind arity state-position arguments]} operation]
    (when-not (and (= :target kind)
                   (integer? arity)
                   (pos? arity)
                   (integer? state-position)
                   (<= 0 state-position)
                   (< state-position arity)
                   (vector? arguments)
                   (= (dec arity) (count arguments))
                   (every? #(= {:kind :generated :type (:type %)} %) arguments))
      (usage! :unsupported-operation
              {:rule (:id rule) :operation operation}))))

(defn- supported-graph! [g selected? rules]
  (when-not (= :adapter-required (:execution g))
    (usage! :unsupported-execution {:execution (:execution g)}))
  (when-not (= #{:declarative} (:capabilities g))
    (usage! :unsupported-capabilities {:capabilities (:capabilities g)}))
  (when (and (not selected?)
             (seq (remove #{:generated-arguments} (:features g))))
    (usage! :unsupported-features
            {:features (set (remove #{:generated-arguments} (:features g)))}))
  (when (seq (:invariants g))
    (usage! :unsupported-invariants {:invariants (mapv :id (:invariants g))}))
  (when-not (and (vector? (:start g)) (= 2 (count (:start g))))
    (usage! :unsupported-start {:start (:start g)}))
  (when-not (seq rules)
    (usage! :no-rules {:graph (:id g)}))
  (doseq [rule rules] (supported-operation! rule))
  g)

(defn- operation-selection [g requested]
  (let [all (vec (distinct (map #(get-in % [:operation :name]) (:rules g))))
        known (set all)]
    (if requested
      (let [unknown (vec (remove known requested))]
        (when (seq unknown)
          (usage! :unknown-operations {:operations unknown :known all}))
        {:operations requested
         :omitted (vec (remove (set requested) all))
         :rules (filterv #(contains? (set requested)
                                     (get-in % [:operation :name]))
                         (:rules g))})
      {:operations all :omitted [] :rules (:rules g)})))

(defn- reachable-states [start rules]
  (loop [reached #{start}]
    (let [next (into reached
                     (mapcat :targets)
                     (filter #(contains? reached (:from %)) rules))]
      (if (= reached next) reached (recur next)))))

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

(defn- target-arguments [value state-position generated]
  (let [generated (vec generated)]
    (vec (concat (subvec generated 0 state-position)
                 [value]
                 (subvec generated state-position)))))

(defn- apply-operation
  [{:keys [state-types tenv target-operation operation-shape allowed rule-id]}
   {:keys [state value] :as current} generated]
  (when-not (and (map? current) (= #{:state :value} (set (keys current))))
    (usage! :invalid-current {:rule rule-id}))
  (let [types (into {} state-types)]
    (when-not (contains? types state)
      (usage! :unknown-current-state {:rule rule-id :state state}))
    (when-not (contains? allowed state)
      (usage! :operation-not-eligible {:rule rule-id :state state}))
    (when-not (conforms? tenv (get types state) value)
      (usage! :current-value-outside-state {:rule rule-id :state state :value value}))
    (let [arguments (:arguments operation-shape)]
      (when-not (and (vector? generated) (= (count arguments) (count generated)))
        (usage! :invalid-generated-arguments
                {:rule rule-id :expected (count arguments)}))
      (doseq [[index argument value] (map vector (range) arguments generated)]
        (when-not (conforms? tenv (:type argument) value)
          (usage! :generated-argument-outside-type
                  {:rule rule-id
                   :argument index
                   :declared-type (:type argument)})))
      (let [actual (try (apply target-operation
                               (target-arguments value
                                                 (:state-position operation-shape)
                                                 generated))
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
                           :actual actual})))))))

(defn- validate-reachability! [graph-data selection]
  (let [reachable (reachable-states (first (:start graph-data))
                                    (:rules selection))
        unreachable
        (filterv (fn [operation]
                   (not-any? #(and (= operation (get-in % [:operation :name]))
                                   (contains? reachable (:from %)))
                             (:rules selection)))
                 (:operations selection))]
    (when (seq unreachable)
      (usage! :unreachable-operations
              {:operations unreachable :reachable-states reachable}))))

(defn- declarative-context! [spec-ns opts]
  (let [descriptor (descriptors/graph-descriptors
                    spec-ns (select-keys opts [:target]))
        graph-data (select-graph descriptor (:graph opts))
        selection (operation-selection graph-data (:operations opts))
        _ (supported-graph! graph-data (contains? opts :operations)
                            (:rules selection))
        entry (get @surface/registry spec-ns)
        [_ graph-data-internal :as graph-entry]
        (first (filter #(= (:id graph-data) (first %)) (:graphs entry)))
        target (:target descriptor)
        state-types (vec (:states graph-data-internal))
        internal-edges (vec (graph/graph-edges graph-entry))
        all-edges (group-by (comp operation-name :f) internal-edges)
        all-rules (group-by #(get-in % [:operation :name]) (:rules graph-data))
        selected (set (:operations selection))]
    (when-not graph-entry
      (usage! :graph-not-found {:graph (:id graph-data)}))
    (when-not (= (set (keys all-rules)) (set (keys all-edges)))
      (usage! :descriptor-mismatch {:graph (:id graph-data)}))
    (validate-reachability! graph-data selection)
    {:descriptor descriptor
     :graph-data graph-data
     :selection selection
     :entry entry
     :target target
     :state-types state-types
     :edges-by-operation (select-keys all-edges selected)
     :rules-by-operation (select-keys all-rules selected)}))

(defn- resolve-rules!
  [target-ns target edges-by-operation rules-by-operation]
  (let [rules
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
                                         [state (vec (distinct states))])) allowed)]
             {:id (str name)
              :operation operation-map
              :from (set (keys allowed))
              :resolved (resolve-operation! target-ns target name)
              :allowed allowed}))
         (sort-by (comp str key) edges-by-operation))
        ids (mapv :id rules)]
    (when-not (= (count ids) (count (distinct ids)))
      (usage! :duplicate-rule-ids {:rules ids}))
    rules))

(defn- executable-rules [state-types tenv resolved-rules]
  (mapv
   (fn [{:keys [resolved allowed operation] :as rule}]
     (let [context {:state-types state-types
                    :tenv tenv
                    :target-operation resolved
                    :operation-shape operation
                    :allowed allowed
                    :rule-id (:id rule)}
           invoke (partial apply-operation context)]
       (-> rule
           (dissoc :resolved :allowed)
           (assoc :apply! (if (seq (:arguments operation))
                            (fn [current generated]
                              (invoke current generated))
                            (fn [current]
                              (invoke current [])))))))
   resolved-rules))

(defn- finished-plan
  [{:keys [descriptor graph-data selection state-types]} initial rules opts]
  (let [generated? (some (comp seq :arguments :operation) rules)
        version (cond generated? generated-arguments-plan-version
                      (contains? opts :operations) selected-plan-version
                      :else plan-version)]
    (cond-> {:writ/state-graph-explorer-plan version
             :descriptor descriptor
             :graph (:id graph-data)
             :initial initial
             :max-steps (get-in graph-data [:testing :depth])
             :states (set (map first state-types))
             :rules rules}
      (or generated? (contains? opts :operations))
      (assoc :selection
             {:scope (if (seq (:omitted selection)) :partial :complete)
              :operations (:operations selection)
              :omitted (:omitted selection)}))))

(defn state-graph-explorer-plan
  "Build an ephemeral execution plan for one declarative type-state graph.

  Versions 1 and 2 retain the unary callback contract. Version 3 admits
  generated non-state arguments and gives each rule callback the current state
  plus a vector of already-drawn arguments. Writ still owns call ordering,
  target invocation, and landing classification; consumers must not evaluate
  source forms from the accompanying descriptor. Fixed arguments, guards,
  cases, frames, actors, models, projections, and invariants remain unsupported.

  `:operations` selects complete operation groups from a mixed graph. Unary
  selected plans are version 2; plans with generated arguments are version 3.
  Both explicitly record omitted operations, whose unsupported semantics do
  not become exploration claims."
  ([spec-ns] (state-graph-explorer-plan spec-ns {}))
  ([spec-ns opts]
   (checked-opts opts)
   (when-not (symbol? spec-ns)
     (usage! :invalid-spec {:spec spec-ns}))
   (let [{:keys [entry target state-types edges-by-operation rules-by-operation]
          :as context} (declarative-context! spec-ns opts)
         ;; Resolution begins only after declarative validation has completed.
         target-ns (load-target! target)
         resolved-rules (resolve-rules! target-ns target edges-by-operation
                                        rules-by-operation)
         tenv (fit/type-env-of (assoc entry :target target) spec-ns)
         initial (initial-state! spec-ns target tenv state-types
                                 (get-in context [:graph-data :start]))
         rules (executable-rules state-types tenv resolved-rules)]
     (finished-plan context initial rules opts))))
