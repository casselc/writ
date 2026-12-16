(ns writ.behaviour-execution-plan-test
  (:require [clojure.test :refer [deftest is]]
            [writ.spec :as spec]
            [writ.spec.recorded :as recorded]
            [writ.spec-demo.counter-spec]
            [writ.spec-demo.ticket-desk-spec]
            [writ.trace :as trace]))

(def input {:seat 7 :paid 50})

(def good-run
  (trace/trace {:source :test
                :kind :run
                :target 'writ.spec-demo.ticket-desk
                :in input
                :end [:booked {:seat 7 :receipt 50}]}
               [{:kind :step :step 'reserve :value input}
                {:kind :outcome :step 'reserve :outcome :held
                 :value {:seat 7 :paid 50}}
                {:kind :step :step 'pay :value {:seat 7 :paid 50}}
                {:kind :outcome :step 'pay :outcome :paid
                 :value {:seat 7 :receipt 50}}
                {:kind :step :step 'issue :value {:seat 7 :receipt 50}}
                {:kind :outcome :step 'issue :outcome :issued
                 :value {:seat 7 :receipt 50}}
                {:kind :end :out :booked :value {:seat 7 :receipt 50}}]))

(defn- error-of [f]
  (try (f) nil (catch Throwable error error)))

(deftest a-plan-keeps-data-and-authoritative-run-checking-together
  (let [plan (spec/behaviour-execution-plan
              'writ.spec-demo.ticket-desk-spec)]
    (is (= 1 (:writ/behaviour-execution-plan plan)))
    (is (= 'writ.spec-demo.ticket-desk (:target plan)))
    (is (= {:seat 'Int :paid 'Int} (:input plan)))
    (is (= :pass (:result ((:check! plan) input good-run))))
    (is (= :input-mismatch
           (:status ((:check! plan) (assoc input :seat 8) good-run))))
    (is (= :invalid-trace
           (:status ((:check! plan) input (assoc good-run :loop 99)))))))

(deftest effectful-source-replay-limitations-remain-visible-without-rejecting-the-run
  (let [plan (spec/behaviour-execution-plan
              'writ.spec-demo.ticket-desk-spec)
        warning "step replay has external effects"
        verdict (with-redefs [recorded/check-runs
                              (fn [_ _]
                                [{:status :ok :unchecked [warning]}])]
                  ((:check! plan) input good-run))]
    (is (= :pass (:result verdict)))
    (is (= [warning] (get-in verdict [:report :unchecked])))))

(deftest only-behaviour-specs-have-whole-run-plans
  (let [error (error-of #(spec/behaviour-execution-plan
                          'writ.spec-demo.counter-spec))]
    (is (= :not-a-behaviour-spec (:reason (ex-data error))))))
