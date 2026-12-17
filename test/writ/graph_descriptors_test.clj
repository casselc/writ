(ns writ.graph-descriptors-test
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.bank-spec]
            [writ.spec-demo.counter-spec]
            [writ.spec-demo.hatch-spec]
            [writ.spec-demo.onboarding-spec]
            [writ.spec-demo.parity-spec]
            [writ.spec-demo.sort-loosened-spec]
            [writ.spec-demo.till-spec]
            [writ.spec-demo.twolist-spec]
            [writ.spec-demo.turnstile-graph-spec]
            [writ.spec-demo.verdict-spec]
            [writ.spec-demo.vault-spec]))

(defn- graphs [spec-ns]
  (:graphs (spec/graph-descriptors spec-ns)))

(deftest type-state-graphs-are-a-defensive-declarative-projection
  (let [result (spec/graph-descriptors 'writ.spec-demo.counter-spec)
        [graph] (:graphs result)
        low (first (filter #(= :low (:from %)) (:rules graph)))
        high (first (filter #(= :high (:from %)) (:rules graph)))]
    (is (= 1 (:writ/graph-descriptors result)))
    (is (= 'writ.spec-demo.counter (:target result)))
    (is (= {:id 'counter :kind :type-state
            :start [:low [:Low 0]] :final []
            :testing {:depth 30 :runs 50
                      :tested {:high "the climb is long; proof of every multiple of five is left to runs"}}
            :capabilities #{:declarative}}
           (select-keys graph [:id :kind :start :final :testing :capabilities])))
    (is (= #{{:id :low :type 'Low} {:id :high :type 'High}}
           (set (:states graph))))
    (is (= #{:low :high} (set (map :from (:rules graph)))))
    (is (= {:name 'step
            :target 'writ.spec-demo.counter
            :kind :target
            :arity 1
            :state-position 0
            :arguments []}
           (:operation low)))
    (is (= [:high :low] (:targets low)))
    (is (= [:high] (:targets high)))
    (is (empty? (:invariants graph)))
    (testing "the caller's target changes operation resolution, not topology"
      (let [overridden (spec/graph-descriptors
                         'writ.spec-demo.counter-spec
                         {:target 'example.counter-broken})]
        (is (= 'example.counter-broken (:target overridden)))
        (is (= 'example.counter-broken
               (get-in overridden [:graphs 0 :rules 0 :operation :target])))
        (is (= (mapv #(dissoc % :operation) (:rules graph))
               (mapv #(dissoc % :operation) (get-in overridden [:graphs 0 :rules]))))))))

(deftest value-state-graphs-expose-the-complete-domain-and-default
  (let [graph (first (filter #(= :value-state (:kind %))
                            (graphs 'writ.spec-demo.turnstile-graph-spec)))]
    (is (= 'turnstile (:id graph)))
    (is (= 'step (get-in graph [:operation :name])))
    (is (= [[:Locked] [:Unlocked] [:Broken]] (:states graph)))
    (is (= [[:Coin] [:Push] [:Kick] [:Repair]] (:events graph)))
    (is (= :keep (:default-transition graph)))
    (is (= #{[[:Locked] [:Coin] [:Unlocked]]
             [[:Locked] [:Kick] [:Broken]]
             [[:Unlocked] [:Push] [:Locked]]
             [[:Unlocked] [:Kick] [:Broken]]}
           (set (map (juxt :from :event :to) (:rules graph)))))
    (is (= {:never [[[:Unlocked] [:Broken]]]
            :before [[[:Unlocked] [:Broken]]]}
           (:path-constraints graph)))
    (is (= #{:stepwise :exhaustive-domain} (:capabilities graph)))))

(deftest guards-and-invariants-retain-their-source-namespace
  (let [guarded (->> (graphs 'writ.spec-demo.hatch-spec)
                     first :rules (filter :guard) first)
        invariants (-> (graphs 'writ.spec-demo.parity-spec) first :invariants)]
    (is (= {:kind :keep} (:guard-false guarded)))
    (is (= 'writ.spec-demo.hatch-spec (get-in guarded [:guard :source-ns])))
    (is (= #{[:n 'n '(even? n) 'writ.spec-demo.parity-spec]
             [:up 'c '(even? (second c)) 'writ.spec-demo.parity-spec]}
           (set (map (juxt :state :binding :source-form :source-ns) invariants))))))

(deftest actor-roles-are-not-mislabeled-as-implementation-code
  (let [graph (first (graphs 'writ.spec-demo.vault-spec))
        rules (:rules graph)]
    (is (= {:type 'User :role :role} (:actors graph)))
    (is (= #{#{:clerk :owner} #{:owner}} (set (map :actor-roles rules))))
    (is (not-any? :guard rules))
    (is (not-any? :implementation rules))))

(deftest actor-guard-source-does-not-expose-the-synthesized-role-check
  (let [rule (-> (graphs 'writ.spec-demo.till-spec) first :rules first)]
    (is (= #{:clerk :owner} (:actor-roles rule)))
    (is (= '(fn [t u amt] (and (pos? amt) (<= amt 100)))
           (get-in rule [:guard :source-form])))
    (is (not (re-find #"by%" (pr-str (:guard rule)))))))

(deftest rule-features-remain-distinguishable-to-an-adapter
  (let [bank (first (graphs 'writ.spec-demo.bank-spec))
        fixed (-> (graphs 'writ.spec-demo.verdict-spec) first :rules first)
        generated (-> (graphs 'writ.spec-demo.sort-loosened-spec) first :rules first)
        projection (->> (graphs 'writ.spec-demo.parity-spec) first :rules
                        (filter #(= 'second (get-in % [:operation :name]))) first)]
    (is (= #{:cases :frames :generated-arguments :guards} (:features bank)))
    (is (= 2 (count (distinct (map :id (:rules bank))))))
    (is (= [{:kind :fixed :name 'small?}]
           (get-in fixed [:operation :arguments])))
    (is (= [{:kind :generated :type 'Nat}]
           (get-in generated [:operation :arguments])))
    (is (= 1 (get-in generated [:operation :state-position])))
    (is (= :projection (get-in projection [:operation :kind])))
    (is (nil? (get-in projection [:operation :target])))))

(deftest state-models-include-the-view-and-each-model-operation
  (let [graph (first (graphs 'writ.spec-demo.twolist-spec))]
    (is (= #{:generated-arguments :model} (:features graph)))
    (is (= {:view {:name 'items :source-ns 'writ.spec-demo.twolist-spec}
            :operations
            {'dequeue {:name 'take-one :source-ns 'writ.spec-demo.twolist-spec}
             'enqueue {:name 'put :source-ns 'writ.spec-demo.twolist-spec}}}
           (:model graph)))))

(deftest descriptor-order-is-repeatable
  (let [first-result (spec/graph-descriptors 'writ.spec-demo.bank-spec)]
    (is (every? (fn [_] (= first-result (spec/graph-descriptors 'writ.spec-demo.bank-spec)))
                (range 20)))))

(deftest behaviour-graphs-expose-routing-without-promising-stepwise-execution
  (let [[graph] (graphs 'writ.spec-demo.onboarding-spec)]
    (is (= 'onboarding (:id graph)))
    (is (= :behaviour (:kind graph)))
    (is (= 'parse-request (:entry graph)))
    (is (= #{:whole-run} (:capabilities graph)))
    (is (= {:bad {:kind :output :id :error}
            :ok {:kind :step :id 'validate-session}}
           (into {} (map (juxt :id :target) (get-in graph [:steps 0 :outcomes])))))))

(deftest descriptor-options-are-closed
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"unknown options"
                        (spec/graph-descriptors 'writ.spec-demo.counter-spec {:future true})))
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #":target must be a namespace symbol"
                        (spec/graph-descriptors 'writ.spec-demo.counter-spec {:target :counter}))))
