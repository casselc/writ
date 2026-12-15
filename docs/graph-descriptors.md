# Graph descriptors

`writ.spec/graph-descriptors` gives integrations a versioned description of
a spec's graphs without exposing Writ's registry entry:

```clojure
(require '[writ.spec :as writ])

(writ/graph-descriptors 'shop.counter-spec)
(writ/graph-descriptors 'shop.counter-spec {:target 'shop.counter-broken})
```

The result begins with:

```clojure
{:writ/graph-descriptors 1
 :spec 'shop.counter-spec
 :target 'shop.counter
 :graphs [...]}
```

`:target` changes where a consumer resolves operations; it does not change
the graph declared by the spec. Unknown options are rejected. Consumers must
ignore unknown keys within format version 1. A structural or semantic change
to an existing key requires a new format version.

## Graph kinds

Every graph has `:id`, `:kind`, and `:capabilities`.

- `:type-state` describes typed states and declared rules. Each rule names
  its source and target states, target or projection operation, generated or
  fixed non-state arguments, state argument position, guard, and frame when
  present. Invariants and guards retain their source form and namespace for
  display and provenance; consumers must not evaluate them as a substitute
  for Writ's semantics. Its capability is
  `:declarative`: classifying returned values among refinement states still
  requires a Writ-aware adapter or a future runtime API.
- `:value-state` gives the resolved state and event domains, explicit
  transitions, and `:default-transition :keep`. Domains include values
  inferred from field-less data constructors, not just values written in the
  transition table. Its capabilities are `:stepwise` and
  `:exhaustive-domain`.
- `:behaviour` gives the input and output shapes and normalized routing among
  steps, outputs, nested specs, and `all` or `any` branches. Its initial
  capability is only `:whole-run`: joins, shared variables, environment
  events, and nested behavior make a public one-transition executor a
  separate API.

Descriptors are in-process Clojure data. Types, start values, and forms may
contain records or other values that are not portable EDN. Consumers that
persist descriptors must define and validate their own portable projection.

This API deliberately does not return compiled closures, proof caches, or the
mutable registry map. Writ may change those internals without changing the
descriptor format.
