(ns writ.check.backend
  "Process-scoped property-runner selection for Writ's internal checks."
  (:refer-clojure :exclude [resolve]))

(def ^:private supported #{:test-check :hegel})

(defn- configured-backend []
  (let [configured (or (System/getProperty "writ.property.backend")
                       (System/getenv "WRIT_PROPERTY_BACKEND")
                       "test-check")
        selected (keyword configured)]
    (when-not (contains? supported selected)
      (throw (ex-info "unsupported Writ property backend"
                      {:writ/error :unsupported-property-backend
                       :backend configured
                       :supported (vec (sort supported))})))
    selected))

(def ^:private selected (delay (configured-backend)))

(defn backend
  "The process-scoped property backend selected before rewrite namespaces load."
  []
  @selected)

(defn resolve
  "Resolve one engine operation without loading the unselected engine."
  [test-check-symbol hegel-symbol]
  (let [symbol (case (backend)
                 :test-check test-check-symbol
                 :hegel hegel-symbol)]
    (try
      (requiring-resolve symbol)
      (catch Throwable error
        (throw (ex-info "selected Writ property backend is unavailable"
                        {:writ/error :property-backend-unavailable
                         :backend (backend)
                         :symbol symbol}
                        error))))))

(defn quick-check [& arguments]
  (apply (resolve 'clojure.test.check/quick-check
                  'hegel.check/quick-check)
         arguments))
