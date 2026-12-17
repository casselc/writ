(ns writ.spec.refinement
  "Validation and normalization of refinement sampling options."
  (:require [writ.spec.surface :refer [fail!]]))

(defn- finite-double-value? [x]
  (and (number? x)
       (let [x (double x)]
         (and (= x x) (< ##-Inf x ##Inf)))))

(defn- checked-build [nm build]
  (when-not (symbol? build)
    (fail! "`refine " nm "` {:build f}: f names the spec's fn that makes a base value one of the refinement, had: "
           (pr-str build)))
  build)

(defn- checked-range [nm base generate]
  (let [{:keys [kind min max]} generate]
    (when-not (and (map? generate)
                   (= #{:kind :min :max} (set (keys generate)))
                   (= :range kind))
      (fail! "`refine " nm "` :generate is {:kind :range :min finite :max finite}, had: "
             (pr-str generate)))
    (when-not (= 'Double base)
      (fail! "`refine " nm "` :generate :range currently requires base Double, had: "
             (pr-str base)))
    (when-not (and (finite-double-value? min)
                   (finite-double-value? max)
                   (<= (double min) (double max)))
      (fail! "`refine " nm "` :generate range needs finite bounds with :min <= :max, had: "
             (pr-str generate)))
    {:kind :range :min (double min) :max (double max)}))

(defn- checked-base [nm pred generate]
  (when-not (= {:kind :base} generate)
    (fail! "`refine " nm "` :generate :base is exactly {:kind :base}, had: "
           (pr-str generate)))
  (when-not (true? pred)
    (fail! "`refine " nm "` :generate :base requires the literal predicate true"))
  generate)

(defn- checked-generator [nm base pred generate]
  (case (:kind generate)
    :base (checked-base nm pred generate)
    :range (checked-range nm base generate)
    (fail! "`refine " nm "` :generate kind must be :base or :range, had: "
           (pr-str generate))))

(defn checked-options
  "Validate and normalize the optional `refine` sampling declaration."
  [nm base pred opts]
  (when (some? opts)
    (when-not (map? opts)
      (fail! "`refine " nm "` options must be a map, had: " (pr-str opts)))
    (when-let [unknown (seq (remove #{:build :generate} (keys opts)))]
      (fail! "`refine " nm "` has unknown option(s): " (pr-str (vec unknown))))
    (when-not (= 1 (count opts))
      (fail! "`refine " nm "` takes exactly one of :build or :generate, had: "
             (pr-str opts)))
    (if (contains? opts :generate)
      {:generate (checked-generator nm base pred (:generate opts))}
      {:build (checked-build nm (:build opts))})))
