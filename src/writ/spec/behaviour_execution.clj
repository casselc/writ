(ns writ.spec.behaviour-execution
  "Ephemeral execution plans for checking real behaviour runs.

  The data in a plan describes the public seam.  Its `:check!` callback keeps
  Writ's registered graph and value laws authoritative without exposing the
  registry to an execution backend."
  (:require [writ.spec.behaviour-graph :as behaviour]
            [writ.spec.descriptors :as descriptors]
            [writ.spec.recorded :as recorded]
            [writ.spec.surface :as surface]
            [writ.trace :as trace]))

(def ^:private format-version 1)

(defn- usage! [reason data]
  (throw (ex-info "cannot make Writ behaviour execution plan"
                  (assoc data :type ::invalid-behaviour-execution-plan
                         :writ/usage-error? true
                         :reason reason))))

(defn- checked-options [opts]
  (when-not (map? opts)
    (usage! :invalid-options {:options opts}))
  (when-let [unknown (seq (remove #{:target} (keys opts)))]
    (usage! :unknown-options {:options (vec (sort-by pr-str unknown))}))
  (when (and (contains? opts :target) (not (symbol? (:target opts))))
    (usage! :invalid-target {:target (:target opts)}))
  opts)

(defn- verdict [entry input candidate]
  (let [problems (trace/problems candidate)]
    (if (seq problems)
      {:result :fail :status :invalid-trace :errors problems}
      (let [run (trace/as-run candidate)]
        (cond
          (not (contains? run :in))
          {:result :fail :status :missing-input
           :errors ["the run does not identify the generated input"]}

          (not= input (:in run))
          {:result :fail :status :input-mismatch
           :errors ["the run's input is not the generated input"]}

          :else
          (let [report (first (recorded/check-runs entry [candidate]))
                conforms? (= :ok (:status report))]
            {:result (if conforms? :pass :fail)
             :status (:status report)
             :report report}))))))

(defn behaviour-execution-plan
  "Make an ephemeral plan for generated checks of one behaviour spec.

  `:input` and the graph descriptor are inert data. `:check!` accepts the
  generated input and a complete `writ.trace`, and returns a pass/fail verdict.
  It rejects traces for another input. Effectful source replay limitations stay
  visible under the returned report's `:unchecked`; they do not invalidate an
  independently observed run whose graph, temporal patterns, and retained value
  laws conform. `:target` may select an alternate implementation while
  preserving the registered specification."
  ([spec-ns] (behaviour-execution-plan spec-ns {}))
  ([spec-ns opts]
   (checked-options opts)
   (when-not (symbol? spec-ns)
     (usage! :invalid-spec {:spec spec-ns}))
   (require spec-ns)
   (let [registered (get @surface/registry spec-ns)]
     (when-not registered
       (usage! :unknown-spec {:spec spec-ns}))
     (when-not (behaviour/behaviour? registered)
       (usage! :not-a-behaviour-spec {:spec spec-ns}))
     (let [descriptor (descriptors/graph-descriptors
                       spec-ns (select-keys opts [:target]))
           graph (first (:graphs descriptor))
           entry (assoc registered :target (:target descriptor)
                                   :writ.spec/ns spec-ns)]
       {:writ/behaviour-execution-plan format-version
        :spec spec-ns
        :target (:target descriptor)
        :graph (dissoc graph :capabilities)
        :input (:input graph)
        :check! (fn [input candidate] (verdict entry input candidate))}))))
