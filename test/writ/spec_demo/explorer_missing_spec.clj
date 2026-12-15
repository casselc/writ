(ns writ.spec-demo.explorer-missing-spec
  (:require [writ.spec :refer [ann graph refine spec]]))

(spec writ.spec-demo.explorer-missing)

(def starts (atom 0))

(defn start-value []
  (swap! starts inc)
  [:Low 0])

(ann step [Low -> Low])

(refine Low [counter (Tuple Keyword Int)]
  (and (= :Low (first counter)) (zero? (second counter))))

(graph {:start [Low (start-value)]})
