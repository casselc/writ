(ns writ.generated-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [writ.generated :as generated]
            [writ.hegel :as hegel]
            [writ.spec-demo.kernel-laws-spec]
            [writ.spec-demo.runtime-target-spec]))

(def domains
  {'add-commutes {'a {:malli :integer}
                  'b {:malli :integer}}})

(defn- error-of [f]
  (try (f) nil (catch Throwable error error)))

(defn- with-resolver [resolver f]
  (with-redefs-fn {#'writ.generated/resolve-symbol resolver} f))

(defn- test-check-resolver [sym _]
  (condp = sym
    'malli.generator/generator
    (fn [schema]
      (case schema
        :positive (gen/choose 1 20)
        :non-positive (gen/choose -20 0)
        (gen/choose -20 20)))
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

(deftest generated-runtime-target-mode-is-reported
  (with-resolver
    test-check-resolver
    #(let [report (generated/check-laws
                   'writ.spec-demo.runtime-target-spec
                   {:backend :test-check
                    :target-mode :runtime
                    :laws ['normalization-reaches-zero]
                    :domains {'normalization-reaches-zero
                              {'n {:malli :integer}}}
                    :run-options {:test-cases 10 :seed 17}})]
       (is (:ok report))
       (is (= :runtime (get-in report [:provenance :target-mode])))
       (is (false? (get-in report
                           [:provenance :target-source-checked?]))))))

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
                        :target-mode :runtime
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
                  (get-in @seen [1 :run-options])))
           (is (= :runtime (get-in @seen [1 :target-mode])))
           (is (= :runtime (get-in report [:provenance :target-mode])))
           (is (false? (get-in report
                               [:provenance :target-source-checked?]))))))))

(deftest test-check-reports-semantic-paths-and-rejects-vacuity
  (let [mixed {'clamp-stays-in-range
               {'x {:malli :integer}
                'lo {:malli :integer}
                'hi {:malli :integer}}}
        vacuous {'clamp-stays-in-range
                 {'x {:malli :integer}
                  'lo {:malli :positive}
                  'hi {:malli :non-positive}}}
        requirements {'clamp-stays-in-range
                      {:min-hypothesis-true 1
                       :min-hypothesis-false 1
                       :min-conclusion-checks 1}}]
    (with-resolver
      test-check-resolver
      #(let [report (generated/check-laws
                     'writ.spec-demo.kernel-laws-spec
                     {:backend :test-check
                      :laws ['clamp-stays-in-range]
                      :domains mixed
                      :law-coverage requirements
                      :run-options {:test-cases 60 :seed 17}})
             coverage (get-in report [:runs 0 :law-coverage])]
         (is (:ok report))
         (is (= :generation-only (:scope coverage)))
         (is (true? (:confirmed? coverage)))
         (is (pos? (get-in coverage [:counts :hypothesis-true])))
         (is (pos? (get-in coverage [:counts :hypothesis-false])))
         (is (= (get-in coverage [:counts :hypothesis-true])
                (get-in coverage [:counts :conclusion-checks])))))
    (with-resolver
      test-check-resolver
      #(let [report (generated/check-laws
                     'writ.spec-demo.kernel-laws-spec
                     {:backend :test-check
                      :laws ['clamp-stays-in-range]
                      :domains vacuous
                      :law-coverage
                      {'clamp-stays-in-range {:min-hypothesis-true 1}}
                      :run-options {:test-cases 20 :seed 17}})]
         (is (false? (:ok report)))
         (is (= :failed (:status report)))
         (is (zero? (get-in report
                            [:runs 0 :law-coverage :counts
                             :hypothesis-true])))
         (is (false? (get-in report
                             [:runs 0 :law-coverage :passed?])))
         (is (nil? (get-in report [:runs 0 :failure])))))))

(deftest hegel-coverage-is-forwarded-and-normalized
  (let [seen (atom nil)
        requirements {'add-commutes {:min-conclusion-checks 10}}
        evidence {:law 'add-commutes
                  :logic :unconditional
                  :scope :generation-only
                  :confirmed? true
                  :counts {:hypothesis-true 0 :hypothesis-false 0
                           :conclusion-checks 25 :conclusion-passed 25
                           :conclusion-failed 0 :discard-ratio nil}
                  :requirements {:min-conclusion-checks 10}
                  :checks [{:requirement :min-conclusion-checks
                            :expected 10 :actual 25 :passed? true}]
                  :passed? true
                  :result {:backend-specific true}}
        backend-report
        {:ok true :status :passed
         :runs [{:law 'add-commutes :ok true :status :passed
                 :result {:seed 17} :law-coverage evidence}]}]
    (with-resolver
      hegel-resolver
      #(with-redefs [hegel/check-laws
                     (fn [_ opts]
                       (reset! seen opts)
                       backend-report)]
         (let [report (generated/check-laws
                       'writ.spec-demo.kernel-laws-spec
                       {:backend :hegel
                        :laws ['add-commutes]
                        :domains domains
                        :law-coverage requirements})]
           (is (= requirements (:law-coverage @seen)))
           (is (= (dissoc evidence :result)
                  (get-in report [:runs 0 :law-coverage]))))))))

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

(deftest coverage-is-validated-before-integration-resolution
  (let [resolved? (atom false)
        error
        (with-resolver
          (fn [& _] (reset! resolved? true))
          #(error-of
            (fn []
              (generated/check-laws
               'writ.spec-demo.kernel-laws-spec
               {:backend :hegel
                :laws ['add-commutes]
                :domains domains
                :law-coverage
                {'add-commutes {:min-hypothesis-true 1}}}))))]
    (is (= :inapplicable-law-coverage (:reason (ex-data error))))
    (is (false? @resolved?))))
