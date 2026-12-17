(ns writ.spec-demo.refinement-domain-drift)

(defn echo [_] 2000.0)
(defn echo-proposal [proposal] (assoc proposal :priority 2000.0))
(defn echo-proposals [proposals] (rest proposals))
