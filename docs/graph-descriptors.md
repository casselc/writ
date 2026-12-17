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
  for Writ's semantics. Its portable capability is `:declarative`.
  `state-graph-explorer-plan` is the separate in-process runtime seam for the
  supported subset; it keeps classification and target execution Writ-owned.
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

## Optional jolt-hegel exploration

Consumers that add jolt-hegel as a test dependency can use Writ's façade for
generated state-machine exploration:

```clojure
(require '[writ.hegel :as hegel])

(hegel/explore
 'shop.counter-spec
 {:graph 'counter
  :kind :type-state
  :target 'shop.counter
  :run-options {:seed 42 :test-cases 50}})
```

`writ.hegel` loads jolt-hegel only when `explore` or `explore!` is called.
Ordinary Writ users acquire no Hegel or native dependency. The façade supports
qualified value-state graphs and the current type-state explorer-plan subset.
Use `:kind` when a graph name has both projections; ambiguous selection is an
error rather than an implicit preference.

For type-state graphs, `:operations` may select whole operation groups from a
mixed graph. Writ validates the selected declarations, retains every edge for
each selected operation, and records selected and omitted operation names in a
version-2 ephemeral plan. Unsupported semantics on omitted operations do not
block the run, but provenance marks the evidence partial. Unknown, duplicate,
unsupported, or unreachable selections fail before target resolution or start
evaluation. Value-state graphs reject `:operations` because their rules model
events rather than independently selectable target operations.

Generated non-state arguments use explorer-plan version 3. Supply
`:argument-generators` as a map from operation symbols to vectors of Hegel
generators, aligned with the operation descriptor's `:arguments` vector. Writ
inserts the current state value at `:state-position`, invokes the target, and
classifies its landing. Hegel draws and shrinks only the supplied values.
Missing, extra, incorrectly sized, or non-generator entries fail before any
target callback runs. A generated value outside its Writ-declared type is also
a configuration error before target invocation; the value is not retained in
error data. Fixed arguments remain unsupported. Value-state graphs reject this
option.

By default, every grouped rule must be applied at least once in at least one
case; this does not prove every source-state edge of a grouped operation ran.
The Writ-owned envelope carries `:evidence :generated` and the unmodified Hegel
result, but not the ephemeral plan or caller run-option callbacks. Set
`:coverage? false` or provide `:stateful-coverage` in `:run-options` to change
the default obligation.

The type-state plan is ephemeral and is never returned or persisted. Writ owns
initial-value evaluation, target resolution, refinement classification, and
edge-local landing checks. jolt-hegel owns generated sequences, shrinking,
coverage, bounded journals, and confirmation. A generated pass is not a proof,
an exhaustive path result, or a final-state reachability result; keep Writ's
ordinary check enabled.

Type-state versions 1 and 2 retain their unary callback contract. Version 3
supports caller-generated arguments and arbitrary valid state positions, but
still rejects fixed arguments, guards, cases, frames, actors, models,
projections, and invariants. Behaviour graphs remain whole-run graphs and are
rejected by this stepwise façade.

Writ does not install or configure jolt-hegel. Follow jolt-hegel's
[installation guide](https://github.com/chucklehead-dev/jolt-hegel/blob/main/docs/INSTALLATION.md),
including its native-library and standalone-resource requirements.

## Optional jolt-hegel law checks

`writ.hegel/check-laws` supplements Writ's ordinary test.check run with native
Hegel exploration while retaining Writ as the semantic authority. It builds a
versioned, ephemeral `law-execution-plan` from the same qualified proposition
and evaluator used by `writ.spec/check`. Hegel never translates the law into a
second property language: it supplies binding values, and Writ returns
`:pass`, `:fail`, or `:discard` after invoking the target implementation.

```clojure
(writ.hegel/check-laws
 'shop.query-spec
 {:laws ['union-commutes 'filter-is-idempotent]
  :run-options {:test-cases 500 :seed 42 :database ""}})
```

Version 1 accepts explicitly selected universal laws without nested
quantifiers. It rejects deferred termination obligations, external assumptions,
and behaviour variables because running a callback without their normal Writ
lifecycle would be unsound. Closed examples and existential witnesses remain
with `writ.spec/check`.

The Hegel backend derives generators for Writ's built-in `Int`, `Nat`, `Bool`,
`String`, `Char`, and `Unit` binders. Provenance records the exact finite domain
used for each derived binder. For application types or deliberately correlated
values, `:input-generators` may override an individual law with one Hegel
generator returning its complete binding vector. Writ checks its length and
every value's declared type before target invocation. Invalid values are
reported by law, index, and type without copying the value into configuration
errors.

Each selected law runs independently, so its Hegel result has an unambiguous
seed, failure identity, minimized binding map, and replay options. Plans,
callbacks, and generator objects never enter the returned provenance. Failure
results do contain the minimized bindings as counterexample input; apply the
normal Hegel redaction and artifact policy before persisting sensitive values.
