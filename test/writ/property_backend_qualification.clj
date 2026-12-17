(ns writ.property-backend-qualification
  "Real, optional test.check/Hegel qualification owned by Writ.

  Each backend runs in a fresh process. Reports retain semantic outcomes only;
  random streams and engine-specific shrink traces are deliberately not
  compared."
  (:require [clojure.edn :as edn]
            [writ.check.backend :as backend]
            [writ.generated :as generated]
            [writ.prove.rewrite :as rewrite]
            [writ.prove.rewrite.rules :as rules]
            [writ.prove.term :as term]
            [writ.spec-demo.backend-law-drift]
            [writ.spec-demo.backend-law-spec]))

(def ^:private correct-rule
  (first (filter #(= 'count-cons (first %)) rules/pattern-rules)))

(def ^:private broken-rule
  (assoc correct-rule 0 'bad-count-cons 2 [:lit 0]))

(def ^:private law 'clamp-stays-in-range)

(def ^:private law-failure-origin
  "hegel.writ/law-failed/writ.spec-demo.backend-law-spec/clamp-stays-in-range")

(def ^:private law-domains
  {:from :writ
   :overrides {law {'x {:malli [:int {:min -40 :max 40}]}}}})

(def ^:private law-coverage
  {law {:min-hypothesis-true 5
        :min-hypothesis-false 5
        :min-conclusion-checks 5
        :max-discard-ratio 0.9}})

(defn- require! [condition evidence]
  (when-not condition
    (throw (ex-info "Writ property-backend qualification failed" evidence))))

(defn- broken-semantics [counterexample]
  (let [[head-term tail-term] (map second counterexample)
        left (rules/returns
              #(term/evaluate
                [:call 'count [:sq [:econs head-term tail-term]]]))
        right (rules/returns #(term/evaluate [:lit 0]))]
    {:left (second left) :right (second right)}))

(defn- generated-run [selected target]
  (generated/check-laws
   'writ.spec-demo.backend-law-spec
   {:backend selected
    :target target
    :laws [law]
    :domains law-domains
    :law-coverage law-coverage
    :run-options {:test-cases 80 :seed 20261217}
    :backend-options
    (case selected
      :test-check {:max-size 40}
      :hegel {:database "" :verbosity :quiet})}))

(defn- non-vacuous? [run]
  (let [coverage (:law-coverage run)]
    (and (true? (:passed? coverage))
         (pos? (get-in coverage [:counts :hypothesis-true]))
         (pos? (get-in coverage [:counts :hypothesis-false]))
         (pos? (get-in coverage [:counts :conclusion-checks])))))

(defn- semantic-law-failure? [selected run]
  (case selected
    :test-check (= :fail (get-in run [:failure :writ-verdict :result]))
    :hegel (= law-failure-origin (get-in run [:failure :origin]))
    false))

(defn- qualify []
  (let [selected (backend/backend)
        correct (rules/check-rule correct-rule 80 20260930)
        broken (rules/check-rule broken-rule 80 20260931)
        ground (rewrite/ground-check 80 20260932)
        model (rewrite/model-check 80 20260933)
        law-good (generated-run selected 'writ.spec-demo.backend-law)
        law-bad (generated-run selected 'writ.spec-demo.backend-law-drift)
        good-run (get-in law-good [:runs 0])
        bad-run (get-in law-bad [:runs 0])
        report
        {:backend selected
         :rewrite
         {:correct-rule-pass? (:ok correct)
          :broken-rule-detected? (false? (:ok broken))
          :broken-rule (:rule broken)
          :broken-minimum (broken-semantics (:counterexample broken))
          :ground-pass? (:ok ground)
          :model-pass? (:ok model)}
         :law
         {:good-pass? (:ok law-good)
          :mixed-domain? (= :mixed
                            (get-in law-good
                                    [:provenance :domains law :source]))
          :good-non-vacuous? (non-vacuous? good-run)
          :bad-detected? (false? (:ok law-bad))
          :bad-semantic-failure? (semantic-law-failure? selected bad-run)
          :bad-domain-valid? (true? (get-in bad-run
                                            [:failure :domain :valid?]))}}]
    (require!
     (and (#{:test-check :hegel} selected)
          (= selected (:backend correct) (:backend broken)
             (:backend ground) (:backend model))
          (every? true? (concat (vals (dissoc (:rewrite report)
                                              :broken-rule
                                              :broken-minimum))
                                (vals (:law report))))
          (= 'bad-count-cons (get-in report [:rewrite :broken-rule]))
          (= {:left 1 :right 0}
             (get-in report [:rewrite :broken-minimum])))
     {:report report :correct correct :broken broken
      :ground ground :model model :law-good law-good :law-bad law-bad})
    report))

(defn- compare-reports [test-check-path hegel-path]
  (let [test-check (edn/read-string (slurp test-check-path))
        hegel (edn/read-string (slurp hegel-path))
        semantic #(dissoc % :backend)]
    (require! (= :test-check (:backend test-check)) {:report test-check})
    (require! (= :hegel (:backend hegel)) {:report hegel})
    (require! (= (semantic test-check) (semantic hegel))
              {:test-check test-check :hegel hegel})
    {:test-check test-check :hegel hegel}))

(defn -main [& [mode first-path second-path]]
  (case mode
    "run"
    (let [report (qualify)]
      (spit first-path (pr-str report))
      (println "PASS Writ property qualification through" (:backend report)))

    "compare"
    (do
      (compare-reports first-path second-path)
      (println "PASS Writ property backends agree semantically"))

    (throw (ex-info "Expected run OUTPUT or compare TEST_CHECK HEGEL"
                    {:arguments [mode first-path second-path]})))
  (shutdown-agents))
