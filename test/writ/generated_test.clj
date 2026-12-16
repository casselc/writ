(ns writ.generated-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [writ.generated :as generated]
            [writ.hegel :as hegel]
            [writ.spec-demo.kernel-laws-spec]))

(def domains
  {'add-commutes {'a {:malli :integer}
                  'b {:malli :integer}}})

(defn- error-of [f]
  (try (f) nil (catch Throwable error error)))

(defn- with-resolver [resolver f]
  (with-redefs-fn {#'writ.generated/resolve-symbol resolver} f))

(defn- test-check-resolver [sym _]
  (condp = sym
    'malli.generator/generator (fn [_] (gen/choose -20 20))
    'malli.core/validate (fn [_ value] (integer? value))))

(defn- hegel-resolver [sym _]
  (condp = sym
    'hegel.malli/generator (fn [schema] [:hegel-malli schema])
    'malli.core/validate (fn [_ value] (integer? value))
    'hegel.generator/tuple* (fn [generators] {:tuple generators})))

(deftest test-check-runs-a-writ-law-from-binding-domains
  (with-resolver
    test-check-resolver
    #(let [report (generated/check-laws
                   'writ.spec-demo.kernel-laws-spec
                   {:backend :test-check
                    :laws ['add-commutes]
                    :domains domains
                    :run-options {:test-cases 25 :seed 17}})]
       (is (:ok report))
       (is (= :passed (:status report)))
       (is (= :test-check (:backend report)))
       (is (= 25 (get-in report [:runs 0 :cases])))
       (is (= {'add-commutes [{:binding 'a :kind :malli}
                              {:binding 'b :kind :malli}]}
              (get-in report [:provenance :domains])))
       (is (not (contains? report :domains))))))

(deftest hegel-receives-the-same-domains-in-binding-order
  (let [seen (atom nil)
        backend-report
        {:ok true :status :passed
         :runs [{:law 'add-commutes :ok true :status :passed
                 :result {:seed "17"}}]}]
    (with-resolver
      hegel-resolver
      #(with-redefs [hegel/check-laws
                     (fn [spec opts]
                       (reset! seen [spec opts])
                       backend-report)]
         (let [report (generated/check-laws
                       'writ.spec-demo.kernel-laws-spec
                       {:backend :hegel
                        :laws ['add-commutes]
                        :domains domains
                        :run-options {:test-cases 25 :seed 17}
                        :backend-options {:database ""}})]
           (is (:ok report))
           (is (= backend-report (:backend-report report)))
           (is (= {:tuple [[:hegel-malli :integer]
                           [:hegel-malli :integer]]}
                  (get-in @seen [1 :input-generators 'add-commutes])))
           (is (= {:test-cases 25 :seed 17 :database ""}
                  (get-in @seen [1 :run-options]))))))))

(deftest domains-must-name-every-law-and-binding-exactly
  (testing "missing law"
    (let [error (error-of
                 #(generated/check-laws
                   'writ.spec-demo.kernel-laws-spec
                   {:backend :test-check
                    :laws ['add-commutes]
                    :domains {}}))]
      (is (= :domain-law-mismatch (:reason (ex-data error))))))
  (testing "misspelled binding"
    (let [error (error-of
                 #(generated/check-laws
                   'writ.spec-demo.kernel-laws-spec
                   {:backend :test-check
                    :laws ['add-commutes]
                    :domains {'add-commutes
                              {'a {:malli :integer}
                               'not-b {:malli :integer}}}}))]
      (is (= :domain-binding-mismatch (:reason (ex-data error))))
      (is (= ['b] (:missing (ex-data error))))
      (is (= ['not-b] (:unknown (ex-data error)))))))

(deftest integrations-are-resolved-only-after-domain-validation
  (let [resolved? (atom false)
        error
        (with-resolver
          (fn [& _] (reset! resolved? true))
          #(error-of
            (fn []
              (generated/check-laws
               'writ.spec-demo.kernel-laws-spec
               {:backend :test-check
                :laws ['add-commutes]
                :domains {'add-commutes {'a {:malli :integer}}}}))))]
    (is (= :domain-binding-mismatch (:reason (ex-data error))))
    (is (false? @resolved?))))
