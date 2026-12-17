(ns writ.law-execution-plan-test
  (:require [clojure.test :refer [deftest is testing]]
            [writ.spec :as spec]
            [writ.spec-demo.conjoined-implication-spec]
            [writ.spec-demo.kernel-laws :as kernel-laws]
            [writ.spec-demo.kernel-laws-spec]
            [writ.spec-demo.ping-spec]
            [writ.spec-demo.refinement-domain-spec]
            [writ.spec-demo.runtime-target-spec]
            [writ.spec-demo.sign-spec]
            [writ.spec-demo.tally-spec]
            [writ.spec-demo.tree-spec]))

(defn- error-of [f]
  (try (f) nil (catch Throwable error error)))

(deftest portable-refinement-generators-are-validated-while-expanding
  (doseq [form
          ['(writ.spec/refine Bad [x Double] true {})
           '(writ.spec/refine Bad [x Int] true
              {:generate {:kind :range :min 0 :max 1}})
           '(writ.spec/refine Bad [x Double] true
              {:generate {:kind :other :min 0.0 :max 1.0}})
           '(writ.spec/refine Bad [x Double] true
              {:generate {:kind :range :min ##NaN :max 1.0}})
           '(writ.spec/refine Bad [x Double] true
              {:generate {:kind :range :min 2.0 :max 1.0}})
           '(writ.spec/refine Bad [x {:op Keyword}] (= :ok (:op x))
              {:generate {:kind :base}})
           '(writ.spec/refine Bad [x (Index :id Member)] true
              {:generate {:kind :base}})
           '(writ.spec/refine Bad [x {:op Keyword}] true
              {:generate {:kind :base :extra true}})
           '(writ.spec/refine Bad [x Double] true
              {:build settle
               :generate {:kind :range :min 0.0 :max 1.0}})]]
    (is (thrown? Exception (macroexpand-1 form)) (pr-str form))))

(deftest runtime-target-mode-is-explicit-and-source-unchecked
  (let [default-error
        (error-of #(spec/law-execution-plan
                    'writ.spec-demo.runtime-target-spec
                    {:laws ['normalization-reaches-zero]}))
        plan (spec/law-execution-plan
              'writ.spec-demo.runtime-target-spec
              {:laws ['normalization-reaches-zero]
               :target-mode :runtime})]
    (is (= :static-check-failed (:reason (ex-data default-error))))
    (is (= {:result :pass :path :unconditional}
           ((get-in plan [:laws 0 :evaluate!]) [7]))))
  (is (false? (:ok (spec/check 'writ.spec-demo.runtime-target-spec
                               {:target-mode :runtime
                                :prove false})))
      "ordinary checks never inherit the generated runtime-source bypass")
  (let [error (error-of #(spec/law-execution-plan
                          'writ.spec-demo.runtime-target-spec
                          {:laws ['normalization-reaches-zero]
                           :target-mode :automatic}))]
    (is (= :invalid-target-mode (:reason (ex-data error))))))

(deftest a-law-plan-keeps-evaluation-owned-by-writ
  (let [plan (spec/law-execution-plan
              'writ.spec-demo.kernel-laws-spec
              {:laws ['add-commutes]})
        law (first (:laws plan))]
    (is (= 2 (:writ/law-execution-plan plan)))
    (is (= 'writ.spec-demo.kernel-laws-spec (:spec plan)))
    (is (= 'writ.spec-demo.kernel-laws (:target plan)))
    (is (= {} (:types plan)))
    (is (= 'add-commutes (:id law)))
    (is (= [{:name 'a :type 'Int} {:name 'b :type 'Int}]
           (:bindings law)))
    (is (= {:kind :unconditional} (:logic law)))
    (is (= {:result :pass :path :unconditional}
           ((:evaluate! law) [2 -7])))))

(deftest data-descriptors-are-reachable-stable-and-recursive
  (let [shape-plan
        (spec/law-execution-plan
         'writ.spec-demo.kernel-laws-spec
         {:laws ['an-area-is-not-negative]})
        tree-plan
        (spec/law-execution-plan
         'writ.spec-demo.tree-spec
         {:laws ['size-counts]})
        nested-plan
        (spec/law-execution-plan
         'writ.spec-demo.ping-spec
         {:laws ['a-tree-is-one-more-than-its-forest]})]
    (is (= {'Shape
            {:kind :data
             :parameters []
             :constructors [{:tag :circle :fields ['Nat]}
                            {:tag :rect :fields ['Nat 'Nat]}]}}
           (:types shape-plan)))
    (is (= {'Tree
            {:kind :data
             :parameters []
             :constructors [{:tag :Leaf :fields []}
                            {:tag :Node :fields ['Tree 'Nat 'Tree]}]}}
           (:types tree-plan)))
    (is (= {'Tree
            {:kind :data
             :parameters []
             :constructors [{:tag :node :fields ['(List Tree)]}]}}
           (:types nested-plan)))
    (is (= (:types tree-plan)
           (read-string (pr-str (:types tree-plan)))))))

(deftest generated-refinement-descriptors-use-plan-v3-and-nest-in-data
  (let [direct (spec/law-execution-plan
                'writ.spec-demo.refinement-domain-spec
                {:laws ['priorities-round-trip]})
        nested (spec/law-execution-plan
                'writ.spec-demo.refinement-domain-spec
                {:laws ['nested-priorities-retain-their-shape
                        'proposal-lists-round-trip
                        'range-refinements-still-nest-in-data]})
        outside (error-of
                 #((get-in direct [:laws 0 :evaluate!]) [1001.0]))
        descriptor {:kind :refinement
                    :base 'Double
                    :generate {:kind :range :min -1000.0 :max 1000.0}}]
    (is (= 3 (:writ/law-execution-plan direct)))
    (is (= {'Prio descriptor} (:types direct)))
    (is (= 3 (:writ/law-execution-plan nested)))
    (is (= descriptor (get-in nested [:types 'Prio])))
    (is (= {:kind :refinement
            :base {:op 'Keyword :priority 'Prio}
            :generate {:kind :base}}
           (get-in nested [:types 'Proposal])))
    (is (= {:kind :data
            :parameters []
            :constructors [{:tag :PriorityBox :fields ['Prio]}]}
           (get-in nested [:types 'PriorityBox])))
    (is (= :binding-outside-type (:reason (ex-data outside))))
    (is (= 'Prio (:declared-type (ex-data outside))))
    (is (= (:types nested) (read-string (pr-str (:types nested)))))))

(deftest implication-verdicts-identify-the-semantic-path
  (let [plan (spec/law-execution-plan
              'writ.spec-demo.kernel-laws-spec
              {:laws ['clamp-stays-in-range]})
        law (first (:laws plan))
        evaluate! (:evaluate! law)]
    (is (= {:kind :implication} (:logic law)))
    (is (= {:result :pass :path :hypothesis-true}
           (evaluate! [0 -1 1])))
    (is (= {:result :discard :path :hypothesis-false}
           (evaluate! [0 1 -1])))
    (with-redefs [kernel-laws/clamp (fn [_ _ _] 100)]
      (is (= :hypothesis-true (:path (evaluate! [0 -1 1]))))
      (is (= :fail (:result (evaluate! [0 -1 1])))))))

(deftest a-structural-implication-under-conjunction-retains-its-path
  (let [plan (spec/law-execution-plan
              'writ.spec-demo.conjoined-implication-spec
              {:laws ['positive-values-echo-and-all-values-are-stable]})
        law (first (:laws plan))]
    (is (= {:kind :implication} (:logic law)))
    (is (= {:result :discard :path :hypothesis-false}
           ((:evaluate! law) [0])))
    (is (= {:result :pass :path :hypothesis-true}
           ((:evaluate! law) [1])))))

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

(deftest assumed-functions-run-as-real-code-without-claiming-their-obligations
  (let [plan (spec/law-execution-plan
              'writ.spec-demo.tally-spec
              {:laws ['each-count-is-how-often]})
        evaluate! (get-in plan [:laws 0 :evaluate!])]
    (is (= [{:name 'xs :type '(List Nat)}
            {:name 'x :type 'Nat}]
           (get-in plan [:laws 0 :bindings])))
    (is (= {:result :pass :path :unconditional}
           (evaluate! [[1 2 1] 1])))))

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
