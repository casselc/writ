(ns writ.spec-demo.argument-counter-spec
  (:require [writ.spec :refer [ann graph refine spec]]))

(spec writ.spec-demo.argument-counter)

(refine Count [value (Tuple Keyword Int)] (= :Count (first value)))

(ann add-left [Int Count -> Count])
(ann add-right [Count Int -> Count])

(graph {:name counter-with-arguments
        :start [Count [:Count 0]]})
