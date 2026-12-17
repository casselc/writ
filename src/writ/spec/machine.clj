(ns writ.spec.machine
  "Shared internals for graphs of values.")

(defn- enum-values
  "Every value of type t, when it has only field-less constructors (or is
  Bool), in declaration order; nil otherwise."
  [t data]
  (cond
    (= 'Bool t) [true false]
    (symbol? t)
    (when-let [form (first (filter #(= t (second %)) data))]
      (let [constructors (remove vector? (drop 2 form))]
        (when (every? symbol? constructors)
          (mapv (fn [constructor] [(keyword (name constructor))]) constructors))))
    :else nil))

(defn domain
  "[states events] a machine's step is checked over."
  [[_ {:keys [step start transitions final states events]}] {:keys [anns data]}]
  (let [signature (get anns step)
        listed (distinct (concat [start] (keys transitions)
                                 (mapcat vals (vals transitions)) final))]
    [(vec (or states (enum-values (first (:params signature)) data) listed))
     (vec (or events (enum-values (second (:params signature)) data)
              (distinct (mapcat keys (vals transitions)))))]))
