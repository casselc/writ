(ns writ.generated-test
  (:require [clojure.test :refer [deftest is testing]]
            [clojure.test.check.generators :as gen]
            [writ.generated :as generated]
            [writ.hegel :as hegel]
            [writ.spec :as spec]
            [writ.spec-demo.backend-law-drift]
            [writ.spec-demo.backend-law-spec]
            [writ.spec-demo.kernel-laws]
            [writ.spec-demo.kernel-laws-spec]
            [writ.spec-demo.refinement-domain-spec]
            [writ.spec-demo.refinement-domain-drift]
            [writ.spec-demo.runtime-target-spec]))

(def domains
  {'add-commutes {'a {:malli :integer}
                  'b {:malli :integer}}})

(def whole-domain
  {'add-commutes {:malli ::binding-map}})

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

(defn- whole-test-check-resolver [values]
  (fn [sym _]
    (condp = sym
      'malli.generator/generator (fn [_] (gen/elements values))
      'malli.core/validate
      (fn [_ value]
        (= #{'a 'b} (set (keys value)))))))

(defn- hegel-resolver [sym _]
  (condp = sym
    'hegel.malli/generator (fn [schema] [:hegel-malli schema])
    'malli.core/validate (fn [_ value] (integer? value))
    'hegel.generator/fmap (fn [f generator]
                            {:fmap f :generator generator})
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

(deftest test-check-derives-portable-domains-from-writ-types
  (let [resolved? (atom false)]
    (with-resolver
      (fn [& _] (reset! resolved? true))
      #(let [report (generated/check-laws
                     'writ.spec-demo.kernel-laws-spec
                     {:backend :test-check
                      :laws ['add-commutes]
                      :domains {:from :writ}
                      :target-mode :runtime
                      :run-options {:test-cases 25 :seed 17}})]
         (is (:ok report))
         (is (= 25 (get-in report [:runs 0 :cases])))
         (is (= {'add-commutes
                 {:shape :bindings
                  :source :writ
                  :profile :portable-structural-v1
                  :bindings [{:binding 'a :declared-type 'Int}
                             {:binding 'b :declared-type 'Int}]}}
                (get-in report [:provenance :domains])))
         (is (false? @resolved?))))))

(deftest test-check-mixes-writ-and-malli-binding-domains
  (with-resolver
    test-check-resolver
    #(let [report (generated/check-laws
                   'writ.spec-demo.kernel-laws-spec
                   {:backend :test-check
                    :laws ['add-commutes]
                    :domains
                    {:from :writ
                     :overrides
                     {'add-commutes {'b {:malli :positive}}}}
                    :target-mode :runtime
                    :run-options {:test-cases 25 :seed 17}})]
       (is (:ok report))
       (is (= {:shape :bindings
               :source :mixed
               :profile :portable-structural-v1
               :bindings [{:binding 'a :source :writ
                           :declared-type 'Int}
                          {:binding 'b :source :malli}]}
              (get-in report [:provenance :domains 'add-commutes]))))))

(deftest test-check-runs-a-writ-law-from-one-binding-map-domain
  (with-resolver
    (whole-test-check-resolver [{'b 2 'a 1} {'a -3 'b 7}])
    #(let [report (generated/check-laws
                   'writ.spec-demo.kernel-laws-spec
                   {:backend :test-check
                    :laws ['add-commutes]
                    :domains whole-domain
                    :run-options {:test-cases 12 :seed 17}})]
       (is (:ok report))
       (is (= {'add-commutes
               {:shape :binding-map
                :kind :malli
                :bindings ['a 'b]}}
              (get-in report [:provenance :domains]))))))

(deftest test-check-reports-a-minimized-whole-binding-map
  (let [smallest {'x 0 'lo 0 'hi 0}
        resolver
        (fn [sym _]
          (condp = sym
            'malli.generator/generator
            (fn [_] (gen/elements [smallest {'x 20 'lo -10 'hi 10}]))
            'malli.core/validate
            (fn [_ value]
              (and (= #{'x 'lo 'hi} (set (keys value)))
                   (every? integer? (vals value))))))]
    (with-resolver
      resolver
      #(let [run
             (get-in
              (generated/check-laws
               'writ.spec-demo.backend-law-spec
               {:backend :test-check
                :target 'writ.spec-demo.backend-law-drift
                :target-mode :runtime
                :laws ['clamp-stays-in-range]
                :domains
                {'clamp-stays-in-range {:malli ::clamp-binding-map}}
                :run-options {:test-cases 10 :seed 17}})
              [:runs 0])]
         (is (false? (:ok run)))
         (is (= smallest (get-in run [:failure :input])))
         (is (= {:valid? true :shape :binding-map}
                (get-in run [:failure :schema])))
         (is (= :fail (get-in run [:failure :writ-verdict :result])))))))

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

(deftest hegel-derives-the-same-writ-domains-natively
  (let [seen (atom nil)
        resolved? (atom false)
        backend-report
        {:ok true :status :passed
         :runs [{:law 'add-commutes :ok true :status :passed
                 :result {:seed "17"}}]}]
    (with-resolver
      (fn [& _] (reset! resolved? true))
      #(with-redefs [hegel/check-laws
                     (fn [spec opts]
                       (reset! seen [spec opts])
                       backend-report)]
         (let [report (generated/check-laws
                       'writ.spec-demo.kernel-laws-spec
                       {:backend :hegel
                        :laws ['add-commutes]
                        :domains {:from :writ}
                        :target-mode :runtime
                        :run-options {:test-cases 25 :seed 17}})]
           (is (:ok report))
           (is (= 'writ.spec-demo.kernel-laws-spec (first @seen)))
           (is (not (contains? (second @seen) :input-generators)))
           (is (= {:test-cases 25 :seed 17}
                  (get-in @seen [1 :run-options])))
           (is (false? @resolved?)))))))

(deftest hegel-receives-only-the-malli-binding-override
  (let [seen (atom nil)
        backend-report
        {:ok true :status :passed
         :runs [{:law 'add-commutes :ok true :status :passed
                 :result {:seed "17"}}]}]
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
                        :domains
                        {:from :writ
                         :overrides
                         {'add-commutes {'b {:malli :positive}}}}
                        :target-mode :runtime})]
           (is (:ok report))
           (is (not (contains? @seen :input-generators)))
           (is (= [:hegel-malli :positive]
                  (get-in @seen
                          [:binding-generators 'add-commutes 'b]))))))))

(deftest derived-domains-cover-parameterized-recursive-data
  (let [constructor-counts (atom {})
        tree? (fn tree? [value]
                (and (vector? value)
                     (case (first value)
                       :Leaf (= 1 (count value))
                       :Node (and (= 3 (count value))
                                  (integer? (second value))
                                  (tree? (nth value 2)))
                       false)))
        plan {:writ/law-execution-plan 2
              :spec 'example.tree-spec
              :target 'example.tree
              :types {'Tree {:kind :data
                             :parameters ['a]
                             :constructors
                             [{:tag :Leaf :fields []}
                              {:tag :Node :fields ['a '(Tree a)]}]}}
              :laws [{:id 'trees-conform
                      :bindings [{:name 'tree :type '(Tree Int)}]
                      :logic {:kind :unconditional}
                      :evaluate! (fn [[tree]]
                                   (swap! constructor-counts update
                                          (first tree) (fnil inc 0))
                                   {:result (if (tree? tree) :pass :fail)
                                    :path :unconditional})}]}
        resolved? (atom false)]
    (with-resolver
      (fn [& _] (reset! resolved? true))
      #(with-redefs [spec/law-execution-plan (fn [& _] plan)]
         (let [report (generated/check-laws
                       'example.tree-spec
                       {:backend :test-check
                        :laws ['trees-conform]
                        :domains {:from :writ}
                        :run-options {:test-cases 50 :seed 17}})]
           (is (:ok report))
           (is (= 50 (get-in report [:runs 0 :cases])))
           (is (pos? (get @constructor-counts :Node 0)))
           (is (false? @resolved?)))))))

(deftest generated-refinement-ranges-work-directly-and-nested
  (let [plan (spec/law-execution-plan
              'writ.spec-demo.refinement-domain-spec
              {:laws ['priorities-round-trip
                      'nested-priorities-retain-their-shape
                      'proposal-lists-round-trip]})
        priority-generator
        (#'writ.generated/writ-type-generator (:types plan) 'Prio #{})
        proposal-generator
        (#'writ.generated/writ-type-generator (:types plan) 'Proposal #{})
        proposal-list-generator
        (#'writ.generated/writ-type-generator (:types plan) '(List Proposal) #{})
        priorities (gen/sample priority-generator 200)
        proposals (gen/sample proposal-generator 200)
        proposal-lists (gen/sample proposal-list-generator 200)
        report (generated/check-laws
                'writ.spec-demo.refinement-domain-spec
                {:backend :test-check
                 :laws ['priorities-round-trip
                        'nested-priorities-retain-their-shape
                        'proposal-lists-round-trip]
                 :domains {:from :writ}
                 :run-options {:test-cases 80 :seed 17}})]
    (is (= 3 (:writ/law-execution-plan plan)))
    (is (every? #(and (double? %)
                      (= % %)
                      (<= -1000.0 % 1000.0))
                priorities))
    (is (every? #(and (= #{:op :priority} (set (keys %)))
                      (keyword? (:op %))
                      (double? (:priority %))
                      (<= -1000.0 (:priority %) 1000.0))
                proposals))
    (is (every? #(every? (fn [proposal]
                           (and (keyword? (:op proposal))
                                (<= -1000.0 (:priority proposal) 1000.0)))
                         %)
                proposal-lists))
    (is (:ok report))
    (is (= #{'priorities-round-trip
             'nested-priorities-retain-their-shape
             'proposal-lists-round-trip}
           (set (map :law (:runs report)))))))

(deftest transparent-refinement-failures-shrink-through-the-base-shape
  (let [run (get-in
             (generated/check-laws
              'writ.spec-demo.refinement-domain-spec
              {:backend :test-check
               :target 'writ.spec-demo.refinement-domain-drift
               :target-mode :runtime
               :laws ['proposal-lists-round-trip]
               :domains {:from :writ}
               :run-options {:test-cases 80 :seed 17}})
             [:runs 0])
        proposals (get-in run [:failure :input 'proposals])]
    (is (false? (:ok run)))
    (is (seq proposals))
    (is (every? #(and (keyword? (:op %))
                      (<= -1000.0 (:priority %) 1000.0))
                proposals))
    (is (true? (get-in run [:failure :domain :valid?])))
    (is (= :fail (get-in run [:failure :writ-verdict :result])))))

(deftest transparent-refinement-alias-cycles-are-not-generated
  (let [types {'A {:kind :refinement :base 'B :generate {:kind :base}}
               'B {:kind :refinement :base 'A :generate {:kind :base}}}
        error (error-of
               #(#'writ.generated/writ-law-generators
                 {:types types}
                 {:id 'cycle}
                 {:bindings ['x] :types ['A] :overrides {}}))]
    (is (= :unsupported-writ-domain (:reason (ex-data error))))
    (is (= 'A (:declared-type (ex-data error))))))

(deftest generated-refinement-failures-shrink-within-the-declared-range
  (let [run (get-in
             (generated/check-laws
              'writ.spec-demo.refinement-domain-spec
              {:backend :test-check
               :target 'writ.spec-demo.refinement-domain-drift
               :target-mode :runtime
               :laws ['priorities-round-trip]
               :domains {:from :writ}
               :run-options {:test-cases 40 :seed 17}})
             [:runs 0])
        priority (get-in run [:failure :input 'priority])]
    (is (false? (:ok run)))
    (is (double? priority))
    (is (<= -1000.0 priority 1000.0))
    (is (true? (get-in run [:failure :domain :valid?])))
    (is (= :fail (get-in run [:failure :writ-verdict :result])))))

(deftest portable-structural-profile-generates-conforming-shapes
  (doseq [[shape conforms?]
          [['Nat nat-int?]
           ['Bool boolean?]
           ['String string?]
           ['Char char?]
           ['Keyword keyword?]
           ['Unit nil?]
           [42 #(= 42 %)]
           ['(Opt Int) #(or (nil? %) (integer? %))]
           ['(Or Bool Int) #(or (boolean? %) (integer? %))]
           ['(Tuple Int Bool)
            #(and (vector? %) (= 2 (count %))
                  (integer? (first %)) (boolean? (second %)))]
           ['(Vec Int) #(and (vector? %) (every? integer? %))]
           ['(List Int) #(and (list? %) (every? integer? %))]
           ['(Set Int) #(and (set? %) (every? integer? %))]
           ['(Map Keyword Int)
            #(and (map? %) (every? keyword? (keys %))
                  (every? integer? (vals %)))]
           [{:name 'String :n 'Nat}
            #(and (= #{:name :n} (set (keys %)))
                  (string? (:name %)) (nat-int? (:n %)))]]]
    (let [generator (#'writ.generated/writ-type-generator {} shape #{})]
      (is (some? generator) (str "generator for " (pr-str shape)))
      (is (every? conforms? (gen/sample generator 40))
          (str "conforming values for " (pr-str shape))))))

(deftest unsupported-writ-domains-fail-before-optional-integrations-load
  (let [plan {:writ/law-execution-plan 2
              :spec 'example.secret-spec
              :target 'example.secret
              :types {}
              :laws [{:id 'secret-law
                      :bindings [{:name 'secret :type 'Secret}]
                      :logic {:kind :unconditional}
                      :evaluate! (constantly {:result :pass
                                              :path :unconditional})}]}
        resolved? (atom false)
        hegel-called? (atom false)]
    (doseq [backend [:test-check :hegel]]
      (reset! resolved? false)
      (reset! hegel-called? false)
      (let [error
            (with-resolver
              (fn [& _] (reset! resolved? true))
              #(with-redefs [spec/law-execution-plan (fn [& _] plan)
                             hegel/check-laws
                             (fn [& _] (reset! hegel-called? true))]
                 (error-of
                  (fn []
                    (generated/check-laws
                     'example.secret-spec
                     {:backend backend
                      :laws ['secret-law]
                      :domains {:from :writ}})))))]
        (is (= :unsupported-writ-domain (:reason (ex-data error))))
        (is (= 'Secret (:declared-type (ex-data error))))
        (is (= :supply-domain-override (:remedy (ex-data error))))
        (is (false? @resolved?))
        (is (false? @hegel-called?))))))

(deftest a-malli-override-supplies-an-otherwise-unsupported-binding
  (let [plan {:writ/law-execution-plan 2
              :spec 'example.secret-spec
              :target 'example.secret
              :types {}
              :laws [{:id 'secret-law
                      :bindings [{:name 'secret :type 'Secret}]
                      :logic {:kind :unconditional}
                      :evaluate! (fn [[secret]]
                                   {:result (if (= :opaque secret) :pass :fail)
                                    :path :unconditional})}]}
        resolver (fn [sym _]
                   (condp = sym
                     'malli.generator/generator (fn [_] (gen/return :opaque))
                     'malli.core/validate (fn [_ value] (= :opaque value))))]
    (with-resolver
      resolver
      #(with-redefs [spec/law-execution-plan (fn [& _] plan)]
         (let [report (generated/check-laws
                       'example.secret-spec
                       {:backend :test-check
                        :laws ['secret-law]
                        :domains
                        {:from :writ
                         :overrides
                         {'secret-law {'secret {:malli :secret}}}}})]
           (is (:ok report))
           (is (= :malli
                  (get-in report [:provenance :domains 'secret-law
                                  :bindings 0 :source]))))))))

(deftest derived-overrides-reject-unknown-and-vacuous-identities
  (doseq [[overrides reason]
          [[{'unknown {'a {:malli :integer}}}
            :unknown-derived-law-overrides]
           [{'add-commutes {'unknown {:malli :integer}}}
            :unknown-derived-binding-overrides]
           [{'add-commutes {}}
            :empty-derived-law-override]]]
    (let [error (error-of
                 #(generated/check-laws
                   'writ.spec-demo.kernel-laws-spec
                   {:backend :test-check
                    :target-mode :runtime
                    :laws ['add-commutes]
                    :domains {:from :writ :overrides overrides}}))]
      (is (= reason (:reason (ex-data error)))))))

(deftest malformed-derived-overrides-use-the-public-usage-error
  (let [error (error-of
               #(generated/check-laws
                 'writ.spec-demo.kernel-laws-spec
                 {:backend :test-check
                  :target-mode :runtime
                  :laws ['add-commutes]
                  :domains {:from :writ :overrides 42}}))]
    (is (= :invalid-derived-overrides (:reason (ex-data error))))
    (is (true? (:writ/usage-error? (ex-data error))))))

(deftest a-whole-law-override-can-coexist-with-another-derived-law
  (let [pass (constantly {:result :pass :path :unconditional})
        plan {:writ/law-execution-plan 2
              :spec 'example.two-laws-spec
              :target 'example.two-laws
              :types {}
              :laws [{:id 'correlated
                      :bindings [{:name 'a :type 'Int}
                                 {:name 'b :type 'Int}]
                      :logic {:kind :unconditional} :evaluate! pass}
                     {:id 'ordinary
                      :bindings [{:name 'n :type 'Int}]
                      :logic {:kind :unconditional} :evaluate! pass}]}
        resolver (whole-test-check-resolver [{'a 1 'b 1}])]
    (with-resolver
      resolver
      #(with-redefs [spec/law-execution-plan (fn [& _] plan)]
         (let [report (generated/check-laws
                       'example.two-laws-spec
                       {:backend :test-check
                        :laws ['correlated 'ordinary]
                        :domains
                        {:from :writ
                         :overrides
                         {'correlated {:malli ::binding-map}}}
                        :run-options {:test-cases 5 :seed 17}})]
           (is (:ok report))
           (is (= :binding-map
                  (get-in report [:provenance :domains 'correlated :shape])))
           (is (= :writ
                  (get-in report [:provenance :domains 'ordinary :source]))))))))

(deftest derived-failures-report-writ-domain-conformance
  (let [run (get-in
             (generated/check-laws
              'writ.spec-demo.backend-law-spec
              {:backend :test-check
               :target 'writ.spec-demo.backend-law-drift
               :target-mode :runtime
               :laws ['clamp-stays-in-range]
               :domains {:from :writ}
               :run-options {:test-cases 100 :seed 17}})
             [:runs 0])]
    (is (false? (:ok run)))
    (is (true? (get-in run [:failure :domain :checked?])))
    (is (true? (get-in run [:failure :domain :valid?])))
    (is (= :writ-evaluator (get-in run [:failure :domain :basis])))
    (is (= :portable-structural-v1
           (get-in run [:failure :domain :profile])))
    (is (= :fail (get-in run [:failure :writ-verdict :result])))
    (is (not (contains? (:failure run) :schema)))))

(deftest mixed-failures-distinguish-derived-and-malli-conformance
  (with-resolver
    test-check-resolver
    #(let [run (get-in
                (generated/check-laws
                 'writ.spec-demo.backend-law-spec
                 {:backend :test-check
                  :target 'writ.spec-demo.backend-law-drift
                  :target-mode :runtime
                  :laws ['clamp-stays-in-range]
                  :domains
                  {:from :writ
                   :overrides
                   {'clamp-stays-in-range {'x {:malli :integer}}}}
                  :run-options {:test-cases 100 :seed 17}})
                [:runs 0])
           domain (get-in run [:failure :domain])]
       (is (false? (:ok run)))
       (is (true? (:valid? domain)))
       (is (= {:source :malli :valid? true}
              (get-in domain [:bindings 'x])))
       (is (= :writ (get-in domain [:bindings 'lo :source])))
       (is (= :writ-evaluator
              (get-in domain [:bindings 'lo :basis]))))))

(deftest hegel-maps-one-binding-map-domain-to-law-order
  (let [seen (atom nil)
        resolver
        (fn [sym _]
          (condp = sym
            'hegel.malli/generator (fn [schema] [:hegel-malli schema])
            'malli.core/validate (fn [_ value] (map? value))
            'hegel.generator/fmap (fn [f generator]
                                    {:fmap f :generator generator})
            'hegel.generator/tuple* (fn [generators] {:tuple generators})))
        backend-report
        {:ok true :status :passed
         :runs [{:law 'add-commutes :ok true :status :passed
                 :result {:seed "17"}}]}]
    (with-resolver
      resolver
      #(with-redefs [hegel/check-laws
                     (fn [_ opts]
                       (reset! seen opts)
                       backend-report)]
         (let [report (generated/check-laws
                       'writ.spec-demo.kernel-laws-spec
                       {:backend :hegel
                        :laws ['add-commutes]
                        :domains whole-domain})
               input-generator
               (get-in @seen [:input-generators 'add-commutes])]
           (is (:ok report))
           (is (= [:hegel-malli ::binding-map]
                  (:generator input-generator)))
           (is (= [1 2] ((:fmap input-generator) {'b 2 'a 1}))))))))

(deftest hegel-failures-retain-the-binding-map-for-either-domain-shape
  (let [input {'a 1 'b 2}
        resolver
        (fn [sym _]
          (condp = sym
            'hegel.malli/generator (fn [schema] [:hegel-malli schema])
            'malli.core/validate
            (fn [schema value]
              (if (= ::binding-map schema)
                (= #{'a 'b} (set (keys value)))
                (integer? value)))
            'hegel.generator/fmap (fn [f generator]
                                    {:fmap f :generator generator})
            'hegel.generator/tuple* (fn [generators] {:tuple generators})))
        backend-report
        {:ok false :status :failed
         :runs [{:law 'add-commutes :ok false :status :failed
                 :result
                 {:seed "17"
                  :failures
                  [{:exception
                    (ex-info "law failed"
                             {:input input :hegel/origin "law/add-commutes"})
                    :reproduced? true}]}}]}]
    (with-resolver
      resolver
      #(with-redefs [hegel/check-laws (fn [& _] backend-report)]
         (doseq [[domain expected-schema]
                 [[domains {:valid? true
                            :bindings (sorted-map 'a true 'b true)}]
                  [whole-domain {:valid? true :shape :binding-map}]]]
           (let [failure
                 (get-in
                  (generated/check-laws
                   'writ.spec-demo.kernel-laws-spec
                   {:backend :hegel
                    :laws ['add-commutes]
                    :domains domain})
                  [:runs 0 :failure])]
             (is (= input (:input failure)))
             (is (= expected-schema (:schema failure)))
             (is (true? (:reproduced? failure)))
             (is (= "law/add-commutes" (:origin failure)))))))))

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

(deftest whole-binding-domains-must-generate-every-binding-exactly
  (let [error
        (with-resolver
          (whole-test-check-resolver [{:a 1 :b 2}])
          #(error-of
            (fn []
              (generated/check-laws
               'writ.spec-demo.kernel-laws-spec
               {:backend :test-check
                :laws ['add-commutes]
                :domains whole-domain
                :run-options {:test-cases 1 :seed 17}}))))]
    (is (= :binding-map-key-mismatch (:reason (ex-data error))))
    (is (= ['a 'b] (:missing (ex-data error))))
    (is (= [:a :b] (:unknown (ex-data error))))))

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
