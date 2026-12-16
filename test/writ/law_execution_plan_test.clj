(ns writ.law-execution-plan-test
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.kernel-laws-spec]
            [writ.spec-demo.sign-spec]))

(defn- error-of [f]
  (try (f) nil (catch Throwable error error)))

(deftest a-law-plan-keeps-evaluation-owned-by-writ
  (let [plan (spec/law-execution-plan
              'writ.spec-demo.kernel-laws-spec
              {:laws ['add-commutes]})
        law (first (:laws plan))]
    (is (= 1 (:writ/law-execution-plan plan)))
    (is (= 'writ.spec-demo.kernel-laws-spec (:spec plan)))
    (is (= 'writ.spec-demo.kernel-laws (:target plan)))
    (is (= 'add-commutes (:id law)))
    (is (= [{:name 'a :type 'Int} {:name 'b :type 'Int}]
           (:bindings law)))
    (is (= {:result :pass} ((:evaluate! law) [2 -7])))))

(deftest generated-values-are-checked-before-the-target-runs
  (let [plan (spec/law-execution-plan
              'writ.spec-demo.kernel-laws-spec
              {:laws ['add-commutes]})
        error (error-of #((get-in plan [:laws 0 :evaluate!]) [1 "secret"]))]
    (is (= :binding-outside-type (:reason (ex-data error))))
    (is (= 1 (:index (ex-data error))))
    (is (= 'Int (:declared-type (ex-data error))))
    (is (not (contains? (ex-data error) :value)))
    (is (not (.contains (ex-message error) "secret")))))

(deftest law-selection-is-exact-and-universal
  (testing "unknown and duplicate selections are refused"
    (is (= :unknown-laws
           (:reason
            (ex-data
             (error-of #(spec/law-execution-plan
                         'writ.spec-demo.kernel-laws-spec
                         {:laws ['not-a-law]}))))))
    (is (= :duplicate-laws
           (:reason
            (ex-data
             (error-of #(spec/law-execution-plan
                         'writ.spec-demo.kernel-laws-spec
                         {:laws ['add-commutes 'add-commutes]})))))))
  (testing "the first version does not pretend a closed example is generated"
    (is (= :unquantified-law
           (:reason
            (ex-data
             (error-of #(spec/law-execution-plan
                         'writ.spec-demo.sign-spec
                         {:laws ['zero-is-0]}))))))))
