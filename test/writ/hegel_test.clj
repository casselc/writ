(ns writ.hegel-test
  (:require [clojure.test :refer [deftest is testing]]
            [writ.hegel :as hegel]
            [writ.spec-demo.argument-counter-spec]
            [writ.spec-demo.counter-spec]
            [writ.spec-demo.hatch-spec]
            [writ.spec-demo.kernel-laws-spec]
            [writ.spec-demo.runtime-target-spec]
            [writ.spec-demo.ticket-blank-spec]
            [writ.spec-demo.turnstile-graph-spec]))

(defn- error-of [f]
  (try (f) nil (catch Throwable error error)))

(defn- fake-backend [seen result]
  {:compile
   (fn
     ([plan]
      (swap! seen assoc :plan plan)
      {:machine {:fake true :rules [{:name "step"}]}
       :run-options {:stateful-step-count (:max-steps plan)}
       :provenance {:source :writ/type-state :graph (:graph plan)}})
     ([plan opts]
      (swap! seen assoc :plan plan :compile-options opts)
      {:machine {:fake true :rules [{:name "add-left"} {:name "add-right"}]}
       :run-options {:stateful-step-count (:max-steps plan)}
       :provenance {:source :writ/type-state :graph (:graph plan)}}))
   :compile-value
   (fn [descriptor opts]
     (swap! seen assoc :descriptor descriptor :value-options opts)
     {:machine {:fake :value :rules [{:name "event-0"}]}
      :provenance {:source :writ/value-state}})
   :compile-laws
   (fn [plan opts]
     (swap! seen assoc :law-plan plan :law-compile-options opts)
     {:properties
      (mapv (fn [{:keys [id logic]}]
              {:law id :logic logic :property (fn [_] :law-ran)})
            (:laws plan))
      :provenance {:source :writ/law :plan-version 2}})
   :law-coverage
   (fn [compiled-law coverage-result requirements]
     (swap! seen assoc :coverage-law (:law compiled-law)
            :coverage-result coverage-result
            :coverage-requirements requirements)
     {:law (:law compiled-law)
      :logic (get-in compiled-law [:logic :kind])
      :scope :generation-only
      :confirmed? true
      :requirements requirements
      :passed? (not= false (:law-coverage-passed? coverage-result))})
   :run-test!
   (fn [opts property]
     (swap! seen
            (fn [state]
              (-> state
                  (assoc :run-options opts :property-result (property nil))
                  (update :run-calls (fnil conj []) opts))))
     result)
   :journal-run!
   (fn [opts machine]
     (swap! seen assoc :journal-options opts :machine machine)
     :journal-ran)})

(defn- with-resolver [resolver f]
  (with-redefs-fn {#'writ.hegel/resolve-backend resolver} f))

(defn- with-backend [backend f]
  (with-resolver (constantly backend) f))

(defn- with-law-backend [backend f]
  (with-redefs-fn {#'writ.hegel/resolve-law-backend (constantly backend)} f))

(deftest requiring-the-integration-does-not-load-hegel
  (is (nil? (find-ns 'hegel.core)))
  (is (nil? (find-ns 'hegel.writ))))

(deftest explore-owns-the-writ-to-hegel-workflow
  (let [seen (atom {})
        result {:passed? true :status :passed}
        report
        (with-backend
          (fake-backend seen result)
          #(hegel/explore
            'writ.spec-demo.counter-spec
            {:run-options {:seed 42 :database ""}
             :journal-options {:max-entries 32}}))]
    (is (= 1 (:writ/hegel report)))
    (is (:ok report))
    (is (= :generated (:evidence report)))
    (is (= 'writ.spec-demo.counter (:target report)))
    (is (= 'counter (:graph report)))
    (is (= result (:result report)))
    (is (not (contains? report :plan)))
    (is (= {:fake true :rules [{:name "step"}]} (:machine @seen)))
    (is (= {:max-entries 32} (:journal-options @seen)))
    (is (= :journal-ran (:property-result @seen)))
    (is (= 50 (get-in @seen [:run-options :test-cases])))
    (is (= 30 (get-in @seen [:run-options :stateful-step-count])))
    (is (= 42 (get-in @seen [:run-options :seed])))
    (is (= {"step" {:min-applied 1 :min-applied-cases 1}}
           (get-in @seen [:run-options :stateful-coverage :rules])))))

(deftest value-state-graphs-use-the-same-writ-entry-point
  (let [seen (atom {})
        report (with-backend
                 (fake-backend seen {:passed? true :status :passed})
                 #(hegel/explore 'writ.spec-demo.turnstile-graph-spec
                                 {:graph 'turnstile :kind :value-state}))]
    (is (= :value-state (:kind report)))
    (is (= :writ/value-state (get-in report [:provenance :source])))
    (is (some #(= 'turnstile (:id %)) (get-in @seen [:descriptor :graphs])))
    (is (= 'turnstile (get-in @seen [:value-options :graph])))
    (is (fn? (get-in @seen [:value-options :resolve-operation])))
    (is (= {"event-0" {:min-applied 1 :min-applied-cases 1}}
           (get-in @seen [:run-options :stateful-coverage :rules])))))

(deftest kind-disambiguates-shared-graph-identities
  (let [descriptor {:graphs [{:id 'turnstile :kind :type-state}
                             {:id 'turnstile :kind :value-state}]}
        error (error-of
               #(#'writ.hegel/select-graph descriptor 'turnstile nil))]
    (is (= :ambiguous-graph (:reason (ex-data error))))
    (is (= ['turnstile 'turnstile] (:matches (ex-data error))))
    (is (= :value-state
           (:kind (#'writ.hegel/select-graph
                   descriptor 'turnstile :value-state))))))

(deftest operation-selection-reaches-the-backend-as-a-versioned-plan
  (let [seen (atom {})
        report
        (with-backend
          (fake-backend seen {:passed? true :status :passed})
          #(hegel/explore 'writ.spec-demo.hatch-spec
                          {:kind :type-state
                           :operations ['open-hatch 'close-hatch]}))]
    (is (:ok report))
    (is (= 2 (get-in @seen [:plan :writ/state-graph-explorer-plan])))
    (is (= {:scope :partial
            :operations ['open-hatch 'close-hatch]
            :omitted ['shove]}
           (get-in @seen [:plan :selection])))
    (is (= #{"open-hatch" "close-hatch"}
           (set (map :id (get-in @seen [:plan :rules])))))))

(deftest generated-argument-options-reach-only-the-type-state-compiler
  (let [seen (atom {})
        left-generator (Object.)
        right-generator (Object.)
        generators {'add-left [left-generator]
                    'add-right [right-generator]}
        report
        (with-backend
          (fake-backend seen {:passed? true :status :passed})
          #(hegel/explore 'writ.spec-demo.argument-counter-spec
                          {:kind :type-state
                           :argument-generators generators}))]
    (is (:ok report))
    (is (= 3 (get-in @seen [:plan :writ/state-graph-explorer-plan])))
    (is (= {:argument-generators generators} (:compile-options @seen)))
    (is (not (contains? report :argument-generators))))
  (let [resolved? (atom false)
        error (with-resolver
                (fn [] (reset! resolved? true))
                #(error-of (fn []
                             (hegel/explore
                              'writ.spec-demo.argument-counter-spec
                              {:argument-generators {:not-a-symbol []}}))))]
    (is (= :invalid-argument-generators (:reason (ex-data error))))
    (is (false? @resolved?)))
  (let [error (with-backend
                (fake-backend (atom {}) {:passed? true :status :passed})
                #(error-of
                  (fn []
                    (hegel/explore 'writ.spec-demo.turnstile-graph-spec
                                   {:kind :value-state
                                    :argument-generators {'step []}}))))]
    (is (= :unsupported-argument-generators (:reason (ex-data error))))))

(deftest caller-coverage-is-preserved-and-defaults-can-be-disabled
  (let [supplied {:rules {"step" {:min-applied 23}}}
        seen (atom {})]
    (with-backend
      (fake-backend seen {:passed? true :status :passed})
      #(hegel/explore 'writ.spec-demo.counter-spec
                      {:run-options {:stateful-coverage supplied}}))
    (is (= supplied (get-in @seen [:run-options :stateful-coverage])))
    (reset! seen {})
    (with-backend
      (fake-backend seen {:passed? true :status :passed})
      #(hegel/explore 'writ.spec-demo.counter-spec {:coverage? false}))
    (is (not (contains? (:run-options @seen) :stateful-coverage)))))

(deftest option-errors-happen-before-backend-resolution
  (let [resolved? (atom false)
        error (with-resolver
                (fn [] (reset! resolved? true))
                #(error-of (fn []
                             (hegel/explore 'writ.spec-demo.counter-spec
                                            {:future true}))))]
    (is (= :unknown-options (:reason (ex-data error))))
    (is (false? @resolved?))))

(deftest unavailable-backends-fail-before-executable-plan-construction
  (let [plan-called? (atom false)
        unavailable (ex-info "jolt-hegel is unavailable"
                             {:writ/error :integration-unavailable
                              :reason :hegel-unavailable})
        error
        (with-redefs-fn
          {#'writ.spec.explorer/state-graph-explorer-plan
           (fn [& _] (reset! plan-called? true) (throw (ex-info "plan ran" {})))
           #'writ.hegel/resolve-backend (fn [] (throw unavailable))}
          #(error-of (fn []
                       (hegel/explore 'writ.spec-demo.counter-spec))))]
    (is (identical? unavailable error))
    (is (false? @plan-called?))))

(deftest explore-bang-throws-the-writ-report
  (let [result {:passed? false :status :failed}
        error (with-backend
                (fake-backend (atom {}) result)
                #(error-of (fn []
                             (hegel/explore! 'writ.spec-demo.counter-spec))))]
    (is (= :hegel-exploration-failed (:writ/error (ex-data error))))
    (is (= result (get-in (ex-data error) [:report :result])))))

(deftest check-laws-runs-each-original-writ-law-independently
  (let [seen (atom {})
        result {:passed? true :status :passed :seed 17}
        report
        (with-law-backend
          (fake-backend seen result)
          #(hegel/check-laws
            'writ.spec-demo.kernel-laws-spec
            {:laws ['add-commutes]
             :run-options {:test-cases 25 :database ""}}))]
    (is (:ok report))
    (is (= :generated (:evidence report)))
    (is (= ['add-commutes] (:laws report)))
    (is (= :writ/law (get-in report [:provenance :source])))
    (is (= result (get-in report [:runs 0 :result])))
    (is (= :law-ran (:property-result @seen)))
    (is (= "writ.spec-demo.kernel-laws-spec/add-commutes"
           (get-in @seen [:run-options :name])))
    (is (= 25 (get-in @seen [:run-options :test-cases])))
    (is (= {} (:law-compile-options @seen)))
    (is (not (contains? report :plan)))
    (is (not (contains? report :input-generators)))))

(deftest check-laws-reports-runtime-target-mode
  (let [seen (atom {})
        report
        (with-law-backend
          (fake-backend seen {:passed? true :status :passed})
          #(hegel/check-laws
            'writ.spec-demo.runtime-target-spec
            {:target-mode :runtime
             :laws ['normalization-reaches-zero]}))]
    (is (:ok report))
    (is (= #{:writ/law-execution-plan :spec :target :types :laws}
           (set (keys (:law-plan @seen))))
        "runtime mode does not change the versioned plan shape")
    (is (= :runtime (get-in report [:provenance :target-mode])))
    (is (false? (get-in report
                        [:provenance :target-source-checked?])))))

(deftest check-laws-forwards-optional-whole-input-overrides
  (let [seen (atom {})
        generator (Object.)]
    (with-law-backend
      (fake-backend seen {:passed? true :status :passed})
      #(hegel/check-laws
        'writ.spec-demo.kernel-laws-spec
        {:laws ['add-commutes]
         :input-generators {'add-commutes generator}}))
    (is (= {'add-commutes generator}
           (get-in @seen [:law-compile-options :input-generators])))))

(deftest law-coverage-uses-separate-confirmed-generation-only-evidence
  (let [seen (atom {})
        requirements {:min-hypothesis-true 2
                      :min-hypothesis-false 1}
        result {:passed? true :status :passed :seed 17}
        report
        (with-law-backend
          (fake-backend seen result)
          #(hegel/check-laws
            'writ.spec-demo.kernel-laws-spec
            {:laws ['clamp-stays-in-range]
             :law-coverage {'clamp-stays-in-range requirements}
             :run-options {:test-cases 25
                           :database ""
                           :coverage {:scope :exploration
                                      :requirements {"application/path"
                                                     {:min-count 1}}}}}))
        run (first (:runs report))
        [normal evidence] (:run-calls @seen)]
    (is (:ok report))
    (is (= 2 (count (:run-calls @seen))))
    (is (= 25 (:test-cases normal)))
    (is (not (contains? normal :phases)))
    (is (not (contains? normal :observations?)))
    (is (contains? normal :coverage))
    (is (= [:generate] (:phases evidence)))
    (is (true? (:observations? evidence)))
    (is (not (contains? evidence :coverage)))
    (is (= "writ.spec-demo.kernel-laws-spec/clamp-stays-in-range/coverage"
           (:name evidence)))
    (is (= requirements (:coverage-requirements @seen)))
    (is (= :implication (get-in run [:law-coverage :logic])))
    (is (true? (get-in run [:law-coverage :confirmed?])))
    (is (= result (get-in run [:law-coverage :result])))))

(deftest a-law-coverage-verdict-is-part-of-the-run-verdict
  (let [seen (atom {})
        result {:passed? true :status :passed
                :law-coverage-passed? false}
        report
        (with-law-backend
          (fake-backend seen result)
          #(hegel/check-laws
            'writ.spec-demo.kernel-laws-spec
            {:laws ['clamp-stays-in-range]
             :law-coverage
             {'clamp-stays-in-range {:min-hypothesis-true 10}}}))]
    (is (false? (:ok report)))
    (is (= :failed (:status report)))
    (is (false? (get-in report [:runs 0 :ok])))
    (is (= :failed (get-in report [:runs 0 :status])))
    (is (false? (get-in report [:runs 0 :law-coverage :passed?])))))

(deftest law-coverage-options-are-checked-before-backend-resolution
  (let [resolved? (atom false)
        invalid (with-redefs-fn
                  {#'writ.hegel/resolve-law-backend
                   (fn [] (reset! resolved? true))}
                  #(error-of
                    (fn []
                      (hegel/check-laws
                       'writ.spec-demo.kernel-laws-spec
                       {:laws ['add-commutes]
                        :law-coverage []}))))]
    (is (= :invalid-law-coverage (:reason (ex-data invalid))))
    (is (false? @resolved?)))
  (let [resolved? (atom false)
        unknown (with-redefs-fn
                  {#'writ.hegel/resolve-law-backend
                   (fn [] (reset! resolved? true))}
                  #(error-of
                    (fn []
                      (hegel/check-laws
                       'writ.spec-demo.kernel-laws-spec
                       {:laws ['add-commutes]
                        :law-coverage
                        {'not-selected {:min-hypothesis-true 1}}}))))]
    (is (= :unknown-law-coverage (:reason (ex-data unknown))))
    (is (= ['not-selected] (:laws (ex-data unknown))))
    (is (false? @resolved?))))

(deftest a-missing-optional-integration-has-a-structured-error
  (let [cause (ex-info "missing namespace" {})
        error (with-resolver
                (fn [] (throw (ex-info "jolt-hegel is unavailable"
                                       {:writ/usage-error? true
                                        :writ/error :integration-unavailable
                                        :integration :jolt-hegel
                                        :reason :hegel-unavailable}
                                       cause)))
                #(error-of (fn []
                             (hegel/explore 'writ.spec-demo.counter-spec))))]
    (is (= :integration-unavailable (:writ/error (ex-data error))))
    (is (= :hegel-unavailable (:reason (ex-data error))))
    (is (identical? cause (ex-cause error)))))

(deftest incompatible-hegel-versions-name-missing-capabilities
  (let [error
        (with-redefs-fn
          {#'clojure.core/requiring-resolve
           (fn [sym]
             (when-not (= 'hegel.writ/value-state-machine sym) identity))}
          #(error-of (fn [] (#'writ.hegel/resolve-backend))))]
    (is (= :incompatible-hegel (:reason (ex-data error))))
    (is (= ['hegel.writ/value-state-machine]
           (:missing-capabilities (ex-data error))))))

(deftest backend-load-failures-are-not-called-missing-dependencies
  (let [cause (ex-info "native setup failed" {:hegel/usage-error? true})
        error
        (with-redefs-fn
          {#'clojure.core/requiring-resolve (fn [_] (throw cause))}
          #(error-of (fn [] (#'writ.hegel/resolve-backend))))]
    (is (= :integration-load-failed (:writ/error (ex-data error))))
    (is (= :hegel-load-failed (:reason (ex-data error))))
    (is (identical? cause (ex-cause error)))))

(deftest check-behavior-owns-the-whole-run-workflow
  (let [seen (atom {})
        executor (fn [_ input] {:input input})
        backend {:compile-behaviour
                 (fn [plan opts]
                   (swap! seen assoc :plan plan :compile-options opts)
                   {:property (fn [_] :checked)
                    :provenance {:source :writ/behaviour}})
                 :run-test!
                 (fn [opts property]
                   (swap! seen assoc :run-options opts
                                      :property-result (property nil))
                   {:passed? true :status :passed})}
        report
        (with-redefs-fn
          {#'writ.hegel/resolve-behaviour-backend (constantly backend)}
          #(hegel/check-behavior
            'writ.spec-demo.ticket-blank-spec
            {:execute executor :run-options {:seed 17 :database ""}}))]
    (is (:ok report))
    (is (= :behaviour (:kind report)))
    (is (= 'writ.spec-demo.ticket-blank (:target report)))
    (is (= 1 (get-in @seen [:plan :writ/behaviour-execution-plan])))
    (is (identical? executor (get-in @seen [:compile-options :execute])))
    (is (= :checked (:property-result @seen)))
    (is (= 17 (get-in @seen [:run-options :seed])))
    (is (= "writ.spec-demo.ticket-blank-spec/ticket-blank"
           (get-in @seen [:run-options :name])))))

(deftest check-behavior-validates-before-resolving-hegel
  (let [resolved? (atom false)
        error (with-redefs-fn
                {#'writ.hegel/resolve-behaviour-backend
                 (fn [] (reset! resolved? true))}
                #(error-of
                  (fn []
                    (hegel/check-behavior
                     'writ.spec-demo.ticket-blank-spec {}))))]
    (is (= :missing-execute (:reason (ex-data error))))
    (is (false? @resolved?))))
