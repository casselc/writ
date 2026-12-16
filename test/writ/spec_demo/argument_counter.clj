(ns writ.spec-demo.argument-counter)

(defn add-left [n [_ current]]
  [:Count (+ n current)])

(defn add-right [[_ current] n]
  [:Count (+ current n)])
