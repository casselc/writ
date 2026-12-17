(ns writ.spec-demo.refinement-domain-spec
  (:require [writ.spec :refer [ann data law refine spec]]))

(spec writ.spec-demo.refinement-domain)

(refine Prio [x Double]
  (<= (Math/abs x) 1000.0)
  {:generate {:kind :range :min -1000.0 :max 1000.0}})

(refine Proposal {:op Keyword, :priority Prio}
  {:generate {:kind :base}})

(data PriorityBox (PriorityBox Prio))

(ann echo [Prio -> Prio])
(ann echo-proposal [Proposal -> Proposal])
(ann echo-proposals [(List Proposal) -> (List Proposal)])

(law priorities-round-trip
  (forall [priority Prio]
    (= priority (echo priority))))

(law nested-priorities-retain-their-shape
  (forall [proposal Proposal]
    (= proposal (echo-proposal proposal))))

(law range-refinements-still-nest-in-data
  (forall [box PriorityBox]
    (= :PriorityBox (first box))))

(law proposal-lists-round-trip
  (forall [proposals (List Proposal)]
    (= proposals (echo-proposals proposals))))
