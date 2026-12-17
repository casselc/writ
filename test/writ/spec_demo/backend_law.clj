(ns writ.spec-demo.backend-law)

(defn clamp [x lo hi]
  (cond (< x lo) lo (> x hi) hi :else x))
