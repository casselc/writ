(ns writ.spec.descriptors
  "A versioned, defensive description of Writ graphs for tools which need
  their declared shape without depending on the spec registry's internal
  representation."
  (:require [writ.spec.behaviour-graph :as behaviour]
            [writ.spec.calls :as calls]
            [writ.spec.graph :as graph]
            [writ.spec.machine :as machine]
            [writ.spec.surface :as surface]
            [writ.arity :as arity]))

(def ^:private format-version 1)

(defn- stable [xs]
  (vec (sort-by pr-str xs)))

(defn- fail! [& xs]
  (apply surface/fail! "`graph-descriptors`: " xs))

(defn- checked-opts [opts]
  (when-not (map? opts)
    (fail! "options must be a map, had " (pr-str opts)))
  (when-let [unknown (seq (remove #{:target} (keys opts)))]
    (fail! "unknown options " (pr-str unknown) "; it takes :target"))
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (fail! ":target must be a namespace symbol, had " (pr-str (:target opts))))
  opts)

(defn- invariant-descriptors [spec-ns graph-name invariants]
  (->> invariants
       (keep-indexed
         (fn [i [g state binding predicate declared-type]]
           (when (= graph-name g)
             {:id [graph-name state i]
              :state state
              :binding (if (vector? binding) (first binding) binding)
              :source-form predicate
              :source-ns spec-ns
              :declared-type declared-type})))
       vec))

(defn- guard-false [x]
  (if (= :keep x)
    {:kind :keep}
    {:kind :state :state x}))

(defn- fixed-argument? [x]
  (and (seq? x) (= 'quote (first x)) (symbol? (second x))))

(defn- argument-descriptor [x]
  (if (fixed-argument? x)
    {:kind :fixed :name (second x)}
    {:kind :generated :type x}))

(defn- source-guard [guard own-when by]
  (if by own-when guard))

(defn- rule-descriptor [spec-ns target {:keys [from f args pos tos guard own-when else case
                                               cases changes by]}]
  (let [operation (or (first (arity/split-name f)) f)
        operation-arity (inc (count args))
        arguments (mapv argument-descriptor args)
        projection? (contains? surface/projections operation)
        declared-guard (source-guard guard own-when by)]
    (cond->
      {:id [from operation pos arguments (or case 0)]
       :from from
       :operation (cond-> {:kind (if projection? :projection :target)
                           :name operation
                           :arity operation-arity
                           :state-position pos
                           :arguments arguments}
                    (not projection?) (assoc :target target))
       :targets (stable tos)}
      declared-guard (assoc :guard {:source-form declared-guard :source-ns spec-ns})
      (or guard by) (assoc :guard-false (guard-false else))
      case (assoc :case case
                  :cases (mapv (fn [{:keys [guard own-when by tos]}]
                                 (cond-> {:targets (stable tos)}
                                   (source-guard guard own-when by)
                                   (assoc :guard {:source-form (source-guard guard own-when by)
                                                  :source-ns spec-ns})
                                   by (assoc :actor-roles by)))
                               cases))
      changes (assoc :changes changes)
      by (assoc :actor-roles by))))

(defn- type-state-features [m rules]
  (cond-> #{}
    (some :guard rules) (conj :guards)
    (some :case rules) (conj :cases)
    (some :changes rules) (conj :frames)
    (some :actor-roles rules) (conj :actors)
    (some #(= :projection (get-in % [:operation :kind])) rules) (conj :projections)
    (some #(some (comp #{:generated} :kind) (get-in % [:operation :arguments])) rules)
    (conj :generated-arguments)
    (some #(some (comp #{:fixed} :kind) (get-in % [:operation :arguments])) rules)
    (conj :fixed-arguments)
    (:model m) (conj :model)))

(defn- model-descriptor [spec-ns {:keys [view steps]}]
  {:view {:name view :source-ns spec-ns}
   :operations (into (sorted-map-by #(compare (pr-str %1) (pr-str %2)))
                     (map (fn [[operation model-operation]]
                            [operation {:name model-operation :source-ns spec-ns}]))
                     steps)})

(defn- type-state-descriptor [spec-ns target invariants [graph-name m :as g]]
  (let [rules (->> (graph/graph-edges g)
                   (map #(rule-descriptor spec-ns target %))
                   (sort-by (comp pr-str :id))
                   vec)
        ids (map :id rules)]
    (when-not (= (count ids) (count (distinct ids)))
      (fail! "graph " graph-name " has rules with duplicate descriptor IDs"))
    (cond->
      {:id graph-name
       :kind :type-state
       :actors (:actors m)
       :states (->> (:states m)
                    (map (fn [[id type]] {:id id :type type}))
                    (sort-by (comp pr-str :id))
                    vec)
       :start (:start m)
       :final (stable (:final m))
       :rules rules
       :invariants (invariant-descriptors spec-ns graph-name invariants)
       :testing (cond-> {:depth (or (:depth m) graph/default-depth)}
                  (:runs m) (assoc :runs (:runs m))
                  (seq (:tested m)) (assoc :tested (:tested m))
                  (seq (:witnesses m)) (assoc :witnesses (:witnesses m)))
       :features (type-state-features m rules)
       :execution :adapter-required
       :capabilities #{:declarative}}
      (:model m) (assoc :model (model-descriptor spec-ns (:model m))))))

(defn- value-state-descriptor [target entry [graph-name m :as value-machine]]
  (let [[states events] (machine/domain value-machine entry)]
    {:id graph-name
     :kind :value-state
     :operation {:name (:step m) :target target}
     :states states
     :events events
     :start (:start m)
     :final (vec (:final m))
     :default-transition :keep
     :rules (->> (calls/table-edges (:transitions m))
                 (map (fn [[from event to]]
                        {:id [from event]
                         :from from
                         :event event
                         :to to}))
                 (sort-by (comp pr-str :id))
                 vec)
     :path-constraints (cond-> {}
                         (seq (:never m)) (assoc :never (:never m))
                         (seq (:before m)) (assoc :before (:before m)))
     :capabilities #{:stepwise :exhaustive-domain}}))

(defn- route-target [target]
  (cond
    (keyword? target) {:kind :output :id target}
    (behaviour/fork? target) {:kind (keyword (name (first target)))
                              :steps (vec (rest target))}
    (behaviour/nested? target) {:kind :nested :target target}
    :else {:kind :step :id target}))

(defn- behaviour-descriptor [entry]
  {:id (behaviour/graph-name entry)
   :kind :behaviour
   :input (:in entry)
   :outputs (or (:out entry)
                (zipmap (behaviour/outs-of entry) (repeat nil)))
   :entry (ffirst (:behaviour-graph entry))
   :steps (mapv (fn [[step outcomes]]
                  {:id step
                   :outcomes (->> outcomes
                                  (map (fn [[outcome target]]
                                         {:id outcome :target (route-target target)}))
                                  (sort-by (comp pr-str :id))
                                  vec)})
                (:behaviour-graph entry))
   :capabilities #{:whole-run}})

(defn graph-descriptors
  "Describe the graphs registered by spec-ns as versioned data.

  The result is a fresh projection, not Writ's registry entry.  Its format is
  intended for integrations and may gain ignorable keys within version 1;
  semantic or structural incompatibilities require a new version.

  :target selects the namespace whose operations an integration should run,
  without changing the declared graph topology."
  ([spec-ns] (graph-descriptors spec-ns {}))
  ([spec-ns opts]
   (checked-opts opts)
   (when-not (symbol? spec-ns)
     (fail! "the spec namespace must be a symbol, had " (pr-str spec-ns)))
   (require spec-ns)
   (let [entry (get @surface/registry spec-ns)]
     (when-not entry
       (fail! "no spec is registered by " spec-ns))
     (when-let [problem (:graph-error entry)]
       (fail! "the spec's state graph is invalid: " problem))
     (let [target (or (:target opts) (:target entry))]
       {:writ/graph-descriptors format-version
        :spec spec-ns
        :target target
        :graphs
        (if (behaviour/behaviour? entry)
          [(behaviour-descriptor entry)]
          (vec
            (concat
              (map #(type-state-descriptor spec-ns target (:invariants entry) %)
                   (:graphs entry))
              (map #(value-state-descriptor target entry %)
                   (:machines entry)))))}))))
