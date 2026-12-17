(ns writ.spec-demo.runtime-target-spec
  (:require [writ.spec :refer [ann law spec]]))

(spec writ.spec-demo.runtime-target {:require :tested})

(ann normalize [Int -> Int])

(law normalization-reaches-zero
  (forall [n Int] (= 0 (normalize n))))
