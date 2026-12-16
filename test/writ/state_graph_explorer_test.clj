(ns writ.state-graph-explorer-test
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.argument-counter :as argument-counter]
            [writ.spec-demo.argument-counter-spec]
            [writ.spec-demo.climb-spec]
            [writ.spec-demo.counter :as counter]
            [writ.spec-demo.counter-drift]
            [writ.spec-demo.counter-spec]
            [writ.spec-demo.explorer-missing-spec :as missing]
            [writ.spec-demo.hatch-spec]))

(defn- error-of [f]
  (try (f) nil (catch Throwable error error)))

(defn- rule [plan]
  (first (:rules plan)))

(defn- without-callbacks [plan]
  (update plan :rules #(mapv (fn [r] (dissoc r :apply!)) %)))

(deftest counter-plan-owns-classification-and-groups-one-operation
  (let [plan (spec/state-graph-explorer-plan 'writ.spec-demo.counter-spec)
        step (rule plan)]
    (is (= 1 (:writ/state-graph-explorer-plan plan)))
    (is (= 'counter (:graph plan)))
    (is (= {:state :low :value [:Low 0]} (:initial plan)))
    (is (= 30 (:max-steps plan)))
    (is (= #{:low :high} (:states plan)))
    (is (= "step" (:id step)))
    (is (= #{:low :high} (:from step)))
    (is (= {:state :high :value [:High 10]}
           ((:apply! step) {:state :low :value [:Low 4]})))
    (is (= {:state :high :value [:High 15]}
           ((:apply! step) {:state :high :value [:High 10]})))
    (is (= (without-callbacks plan)
           (without-callbacks
            (spec/state-graph-explorer-plan 'writ.spec-demo.counter-spec))))))

(deftest invalid-landings-distinguish-unknown-values-from-wrong-edges
  (testing "a value in no declared state"
    (let [plan (spec/state-graph-explorer-plan
                'writ.spec-demo.counter-spec
                {:target 'writ.spec-demo.counter-drift})
          apply! (:apply! (rule plan))
          error (loop [current (:initial plan), n 0]
                  (if (= 23 n)
                    current
                    (let [result (try (apply! current)
                                      (catch Throwable error error))]
                      (if (instance? Throwable result)
                        result
                        (recur result (inc n))))))]
      (is (= :invalid-landing (:writ/error (ex-data error))))
      (is (= :unclassified-value (:reason (ex-data error))))
      (is (= :high (:from (ex-data error))))
      (is (= [:high] (:allowed (ex-data error))))
      (is (= [] (:matching-states (ex-data error))))
      (is (= [:High 96] (:actual (ex-data error))))))
  (testing "a globally valid state which the current edge forbids"
    (let [plan (spec/state-graph-explorer-plan 'writ.spec-demo.counter-spec)
          apply! (:apply! (rule plan))
          error (with-redefs [counter/step (constantly [:Low 0])]
                  (error-of #(apply! {:state :high :value [:High 95]})))]
      (is (= :disallowed-state (:reason (ex-data error))))
      (is (= [:low] (:matching-states (ex-data error))))
      (is (= [:high] (:allowed (ex-data error)))))))

(deftest target-throws-retain-their-cause
  (let [plan (spec/state-graph-explorer-plan 'writ.spec-demo.counter-spec)
        apply! (:apply! (rule plan))
        cause (ex-info "private target detail" {:secret true})
        error (with-redefs [counter/step (fn [_] (throw cause))]
                (error-of #(apply! (:initial plan))))]
    (is (= :target-threw (:writ/error (ex-data error))))
    (is (= "step" (:rule (ex-data error))))
    (is (identical? cause (ex-cause error)))
    (is (not (contains? (ex-data error) :secret)))))

(deftest generated-argument-plans-preserve-call-order-and-classification
  (let [plan (spec/state-graph-explorer-plan
              'writ.spec-demo.argument-counter-spec)
        by-id (into {} (map (juxt :id identity)) (:rules plan))]
    (is (= 3 (:writ/state-graph-explorer-plan plan)))
    (is (= {:scope :complete
            :operations ['add-left 'add-right]
            :omitted []}
           (:selection plan)))
    (is (= {:state :count :value [:Count 3]}
           ((:apply! (by-id "add-left")) (:initial plan) [3])))
    (is (= {:state :count :value [:Count 4]}
           ((:apply! (by-id "add-right")) (:initial plan) [4])))
    (let [error (error-of #((:apply! (by-id "add-left")) (:initial plan) []))]
      (is (:writ/usage-error? (ex-data error)))
      (is (= :invalid-generated-arguments (:reason (ex-data error)))))
    (let [calls (atom 0)
          error (with-redefs [argument-counter/add-left
                              (fn [& _] (swap! calls inc))]
                  (error-of #((:apply! (by-id "add-left"))
                              (:initial plan) ["not-an-int"])))]
      (is (:writ/usage-error? (ex-data error)))
      (is (= :generated-argument-outside-type (:reason (ex-data error))))
      (is (= 0 (:argument (ex-data error))))
      (is (= 'Int (:declared-type (ex-data error))))
      (is (not (contains? (ex-data error) :value)))
      (is (zero? @calls)))
    (let [cause (ex-info "argument target failed" {:private true})
          error (with-redefs [argument-counter/add-left
                              (fn [& _] (throw cause))]
                  (error-of #((:apply! (by-id "add-left"))
                              (:initial plan) [1])))]
      (is (= :target-threw (:writ/error (ex-data error))))
      (is (identical? cause (ex-cause error))))))

(deftest malformed-current-state-never-invokes-the-target
  (let [plan (spec/state-graph-explorer-plan 'writ.spec-demo.counter-spec)
        apply! (:apply! (rule plan))
        calls (atom 0)]
    (with-redefs [counter/step (fn [x] (swap! calls inc) x)]
      (doseq [[reason current]
              [[:invalid-current {:state :low :value [:Low 0] :extra true}]
               [:unknown-current-state {:state :missing :value [:Low 0]}]
               [:current-value-outside-state {:state :high :value [:Low 0]}]]]
        (let [error (error-of #(apply! current))]
          (is (:writ/usage-error? (ex-data error)))
          (is (= reason (:reason (ex-data error)))))))
    (is (zero? @calls))))

(deftest unsupported-semantics-are-rejected-before-a-plan-exists
  (doseq [[reason f]
          [[:unsupported-features
            #(spec/state-graph-explorer-plan 'writ.spec-demo.hatch-spec)]
           [:unsupported-invariants
            #(spec/state-graph-explorer-plan 'writ.spec-demo.climb-spec)]
           [:graph-not-found
            #(spec/state-graph-explorer-plan 'writ.spec-demo.counter-spec
                                             {:graph 'missing})]
           [:unknown-options
            #(spec/state-graph-explorer-plan 'writ.spec-demo.counter-spec
                                             {:future true})]]]
    (let [error (error-of f)]
      (is (:writ/usage-error? (ex-data error)))
      (is (= reason (:reason (ex-data error)))))))

(deftest operation-selection-is-explicit-and-keeps-complete-operation-groups
  (let [plan (spec/state-graph-explorer-plan
              'writ.spec-demo.hatch-spec
              {:operations ['open-hatch 'close-hatch]})]
    (is (= 2 (:writ/state-graph-explorer-plan plan)))
    (is (= {:scope :partial
            :operations ['open-hatch 'close-hatch]
            :omitted ['shove]}
           (:selection plan)))
    (is (= #{"open-hatch" "close-hatch"} (set (map :id (:rules plan)))))
    (is (= {:state :opened :value [:Opened 1]}
           ((:apply! (some #(when (= "open-hatch" (:id %)) %) (:rules plan)))
            (:initial plan))))
    (let [error (error-of #(spec/state-graph-explorer-plan
                            'writ.spec-demo.hatch-spec
                            {:operations ['missing]}))]
      (is (= :unknown-operations (:reason (ex-data error)))))))

(deftest every-operation-resolves-before-the-start-expression-runs
  (reset! missing/starts 0)
  (let [error (error-of #(spec/state-graph-explorer-plan
                          'writ.spec-demo.explorer-missing-spec))]
    (is (= :operation-unavailable (:reason (ex-data error))))
    (is (zero? @missing/starts))))
