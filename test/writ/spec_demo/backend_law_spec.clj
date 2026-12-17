(ns writ.spec-demo.backend-law-spec
  (:require [writ.spec :refer [ann law spec]]))

(spec writ.spec-demo.backend-law)

(ann clamp [Int Int Int -> Int])

(law clamp-stays-in-range
  (forall [x Int, lo Int, hi Int]
    (=> (<= lo hi)
        (and (<= lo (clamp x lo hi))
             (<= (clamp x lo hi) hi)))))
