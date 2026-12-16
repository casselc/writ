(ns writ.spec-demo.conjoined-implication-spec
  (:require [writ.spec :refer [ann law spec]]))

(spec writ.spec-demo.conjoined-implication)

(ann echo-int [Int -> Int])

(law positive-values-echo-and-all-values-are-stable
  (forall [x Int]
    (and (=> (< 0 x) (= x (echo-int x)))
         (= x (echo-int x)))))
