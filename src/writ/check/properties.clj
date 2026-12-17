(ns writ.check.properties
  "Function-level property construction shared by Writ's checker backends."
  (:require [writ.check.backend :as check]))

(defn for-all* [generators property]
  ((check/resolve 'clojure.test.check.properties/for-all*
                  'hegel.check.properties/for-all*)
   generators property))
