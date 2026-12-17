(ns writ.spec-demo.refinement-domain-spec
  (:require [writ.spec :refer [ann data law refine spec]]))

(spec writ.spec-demo.refinement-domain)

(refine Prio [x Double]
  (<= (Math/abs x) 1000.0)
  {:generate {:kind :range :min -1000.0 :max 1000.0}})

(data Proposal (Proposal Prio))

(ann echo [Prio -> Prio])

(law priorities-round-trip
  (forall [priority Prio]
    (= priority (echo priority))))

(law nested-priorities-retain-their-shape
  (forall [proposal Proposal]
    (= :Proposal (first proposal))))
