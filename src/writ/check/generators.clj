(ns writ.check.generators
  "The generator vocabulary shared by Writ's rewrite qualifications."
  (:refer-clojure :exclude [boolean list return vector])
  (:require [writ.check.backend :as check]))

(defn- operation [name]
  (check/resolve (symbol "clojure.test.check.generators" name)
                 (symbol "hegel.check.generators" name)))

(def boolean @(operation "boolean"))

(defn choose [& arguments] (apply (operation "choose") arguments))
(defn elements [& arguments] (apply (operation "elements") arguments))
(defn fmap [& arguments] (apply (operation "fmap") arguments))
(defn frequency [& arguments] (apply (operation "frequency") arguments))
(defn list [& arguments] (apply (operation "list") arguments))
(defn one-of [& arguments] (apply (operation "one-of") arguments))
(defn return [& arguments] (apply (operation "return") arguments))
(defn tuple [& arguments] (apply (operation "tuple") arguments))
(defn vector [& arguments] (apply (operation "vector") arguments))
