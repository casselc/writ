(ns writ.spec-demo.runtime-target)

(defn normalize [n]
  (if (zero? n)
    0
    (normalize 0)))
