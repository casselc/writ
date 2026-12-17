(ns writ.migrate-behaviour-test
  "bin/migrate_behaviour.clj rewrites the retired forms as the
  behaviour-graph DSL's, and leaves a TODO where it cannot."
  (:require [clojure.test :refer [deftest is]]
            [clojure.string :as str]))

(binding [*command-line-args* nil]
  (load-file "bin/migrate_behaviour.clj"))

(def ^:private migrate @(resolve 'migrate-behaviour/migrate))

(deftest a-graph-of-rules-becomes-a-header-and-patterns
  (let [[t todos] (migrate "(ns a.light-spec\n  (:require [writ.spec :refer [spec ann graph]]))\n\n(spec a.light)\n\n(graph signal\n  {:start [Green [:Green 0]]\n   :before [[Yellow Red]]\n   :never [[Red Yellow]]})\n\n(law x true)\n")]
    (is (= [] todos))
    (is (str/includes? t "(graph {:name signal, :start [Green [:Green 0]]})\n(never Red Yellow)\n(before Yellow Red)\n\n(law x true)") t)
    (is (str/includes? t "[writ.spec :refer [spec ann graph never before]]") t)))

(deftest a-graph-named-for-its-target-drops-the-name
  (let [[t] (migrate "(ns a.light-spec\n  (:require [writ.spec :refer [spec graph]]))\n(spec a.light)\n(graph light {})\n")]
    (is (str/includes? t "\n(graph {})\n") t)))

(deftest multiple-retired-state-graphs-require-an-explicit-split
  (let [source
        (str "(ns a.multi-spec (:require [writ.spec :refer [spec graph]]))\n"
             "(spec a.multi)\n"
             "(graph one {:states {:a Int} :edges {}})\n"
             "(graph two {:states {:b String} :edges {}})\n")
        [migrated todos] (migrate source)]
    (is (= source migrated))
    (is (= 1 (count todos)))
    (is (str/includes? (first todos) "split the namespace"))))

(deftest a-machine-becomes-a-graph-of-values
  (let [[t] (migrate (str "(ns a.t-spec (:require [writ.spec :refer [spec data ann machine]]))\n(spec a.t)\n"
                          "(machine turnstile\n  {:step step :start [:Locked]\n   :transitions {[:Unlocked] {[:Push] [:Locked]}\n                 [:Locked] {[:Coin] [:Unlocked]}}\n   :final [[:Locked]]\n   :before [[[:Locked] [:Unlocked]]]})\n"))]
    (is (str/includes? t (str "(graph {:name turnstile, :step step, :final [[:Locked]]}\n"
                              "  [:Locked]   {[:Coin] [:Unlocked]}\n"
                              "  [:Unlocked] {[:Push] [:Locked]})\n"
                              "(before [:Locked] [:Unlocked])"))
        t)
    (is (str/includes? t "[writ.spec :refer [spec data ann graph before]]") t)))

(deftest an-invariant-becomes-an-at-of-its-type
  (let [[t todos] (migrate (str "(ns a.g-spec (:require [writ.spec :refer [spec refine graph invariant]]))\n(spec a.g)\n"
                                "(refine InHeat [g Int] true)\n(graph g {})\n(invariant g :in-heat [g] (even? g))\n"
                                "(invariant g :nowhere [v] (pos? v))\n"))]
    (is (str/includes? t "(at InHeat (fn [g] (even? g)))") t)
    (is (str/includes? t ";; TODO(migrate): (invariant ... :nowhere") t)
    (is (= 1 (count todos)))
    (is (str/includes? t "[writ.spec :refer [spec refine graph at]]") t)))

(deftest a-flow-becomes-calls-with-chains
  (let [[t] (migrate "(ns a.p-spec (:require [writ.spec :refer [spec flow]]))\n(spec a.p)\n(flow handle [req]\n  [req respond :result])\n")]
    (is (str/includes? t "(calls handle [req]\n  [req respond :result])") t)
    (is (str/includes? t ":refer [spec calls]") t)))

(deftest a-behaviour-graph-is-left-alone
  ;; (graph f {:ok :done}) reads like a graph of rules, but in a spec
  ;; whose header gives :in or :out it is a behaviour graph of one step
  (let [s "(ns a.b-spec (:require [writ.spec :refer [spec graph]]))\n(spec a.b {:in {:x Int}})\n(graph f {:ok :done})\n"]
    (is (= [s []] (migrate s)))))

(deftest an-ann-s-guard-becomes-a-when
  (let [[t todos] (migrate (str "(ns a.acct-spec (:require [writ.spec :refer [spec ann refine graph]]))\n(spec a.acct)\n"
                                "(refine Open [a (Tuple Keyword Nat)] (= :Open (first a)))\n"
                                "(ann withdraw [Open Nat -> Open]\n  {:when (fn [a amt] (<= amt (second a)))})\n"
                                "(ann close [Open -> Open] {:requires (fn [a] true) :changes [:x] :by #{:owner}})\n"
                                "(graph {:start [Open [:Open 1]]})\n"))]
    (is (= [] todos))
    (is (str/includes? t "(ann withdraw [Open Nat -> Open])\n(when withdraw (fn [a amt] (<= amt (second a))))\n") t)
    (is (str/includes? t "(ann close [Open -> Open] {:requires (fn [a] true)})\n(changes close [:x])\n(by close #{:owner})\n") t)
    (is (str/includes? t "[writ.spec :refer [spec ann refine graph when changes by]]") t)))

(deftest an-ann-s-cases-become-a-when-of-targets
  (let [[t] (migrate (str "(ns a.bank-spec (:require [writ.spec :refer [spec ann refine graph]]))\n(spec a.bank)\n"
                          "(refine Open [a Nat] true)\n(refine Over [a Nat] true)\n"
                          "(ann withdraw [Open Nat -> (Or Open Over)]\n"
                          "  {:cases [{:when ok?, :changes [:balance], :to Open} {:when short?, :to Over}]})\n"))]
    (is (str/includes? t "(when withdraw {Open ok?, Over short?})\n(changes withdraw {Open [:balance]})") t)))

(deftest a-step-of-a-fn-with-several-anns-is-named-by-its-state
  (let [[t] (migrate (str "(ns a.l-spec (:require [writ.spec :refer [spec ann refine]]))\n(spec a.l)\n"
                          "(refine Green [l Nat] true)\n(refine Red [l Nat] true)\n"
                          "(ann stop [Green Nat -> Red] {:when (fn [l n] (pos? n)) :else Red})\n"
                          "(ann stop [Red Nat -> Red])\n"))]
    (is (str/includes? t "(when [Green stop] (fn [l n] (pos? n)) :else Red)") t)))

(deftest an-ann-s-tested-goes-to-the-graph
  (let [[t] (migrate (str "(ns a.v-spec (:require [writ.spec :refer [spec ann refine graph]]))\n(spec a.v)\n"
                          "(refine A [x Nat] true)\n(ann f [A -> A]\n  {:tested \"why\"})\n(graph {:final [A]})\n"))]
    (is (str/includes? t "(ann f [A -> A])\n(graph {:final [A], :tested {[A f] \"why\"}})") t))
  (let [[t] (migrate (str "(ns a.v-spec (:require [writ.spec :refer [spec ann refine]]))\n(spec a.v)\n"
                          "(refine A [x Nat] true)\n(ann f [A -> A] {:tested \"why\"})\n"))]
    (is (str/includes? t "(ann f [A -> A])\n(graph {:tested {[A f] \"why\"}})") t)
    (is (str/includes? t ":refer [spec ann refine graph]") t)))

(deftest two-cases-into-one-target-are-left-to-you
  (let [[t todos] (migrate (str "(ns a.b-spec (:require [writ.spec :refer [spec ann refine]]))\n(spec a.b)\n"
                                "(refine A [x Nat] true)\n(ann f [A Nat -> A] {:cases [{:when p? :to A} {:when q? :to A}]})\n"))]
    (is (= 1 (count todos)))
    (is (str/includes? t ";; TODO(migrate):") t)))

(deftest reserved-refinement-names-get-an-actionable-nondestructive-todo
  (let [source (str "(ns hyd.memory-spec (:require [writ.spec :refer [spec refine ann graph law]]))\n"
                    "(spec hyd.memory)\n"
                    ";; Unit in a comment is not a type reference.\n"
                    "(def note \"Unit in a string\")\n"
                    "(refine Unit [x Double] (<= 0.0 x 1.0))\n"
                    "(ann similarity [State State -> Unit])\n"
                    "(law quoted (= 'Unit 'Unit))\n"
                    "(law local (let [Unit 1] (= Unit 1)))\n"
                    "(graph memory {})\n")
        [migrated todos] (migrate source)
        todo (first todos)]
    (is (= 1 (count todos)))
    (is (str/includes? todo "`refine Unit`"))
    (is (str/includes? todo "Choose a domain-specific type name"))
    (is (str/includes? todo "(ann similarity ...)"))
    (is (str/includes? todo "(law quoted ...)"))
    (is (str/includes? todo "\n  line 6 (ann similarity ...)"))
    (is (str/includes? todo "review each; no names were changed automatically"))
    (is (str/includes? migrated "(refine Unit [x Double]"))
    (is (str/includes? migrated ";; Unit in a comment"))
    (is (str/includes? migrated "\"Unit in a string\""))
    (is (str/includes? migrated "(law local (let [Unit 1] (= Unit 1)))"))
    (is (str/includes? migrated "(graph {})") migrated)))

(deftest built-in-type-constructors-are-reserved-too
  (let [[migrated todos]
        (migrate (str "(ns a.spec (:require [writ.spec :refer [spec refine]]))\n"
                      "(spec a)\n"
                      "(refine List [x Nat] true)\n"))]
    (is (str/includes? migrated "(refine List [x Nat] true)"))
    (is (= 1 (count todos)))
    (is (str/includes? (first todos) "`refine List`"))))

(deftest refinement-sugar-also-reports-reserved-type-names
  (doseq [declaration ["(brand Unit Nat)"
                       "(record-type Unit [x Nat])"]]
    (let [[migrated todos]
          (migrate (str "(ns a.spec (:require [writ.spec :refer [spec brand record-type]]))\n"
                        "(spec a)\n"
                        declaration "\n"))]
      (is (str/includes? migrated declaration))
      (is (= 1 (count todos)))
      (is (str/includes? (first todos) "`Unit` is reserved")))))
