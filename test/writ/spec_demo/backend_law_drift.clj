(ns writ.spec-demo.backend-law-drift
  "A planted target defect used only by the optional backend qualification.")

(defn clamp
  "Return a value just outside the requested upper bound."
  [_x _lo hi]
  (inc hi))
