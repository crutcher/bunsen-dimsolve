# Processing Stages

> **Status: draft.** This page sets out the stages from a contract's text to a solve, and what each stage checks.
> It follows fdl's pattern: a template's parameters are fixed once, when it is instantiated, and its shapes are
> bound and solved on each call.

## Binding times

Every node of a contract's purified system has a **binding time**: the earliest point at which its value is
known.

| Binding time | Its values are known | Examples |
|----|----|----|
| **constant** | from the text | `32`, `(* 8 4)` |
| **parameter** | once a template is instantiated, then fixed | `tile`, and a `let` sym defined from parameters |
| **call** | on each call: the values the mode binds | the dims of `a`, in the mode that binds `a` |
| **solved** | when the schedule assigns it, on each call | `h_win`, solved from `a₁` |

A node's binding time is the latest of its inputs' binding times. Any of a template's names may be a parameter: a
name that is a constant in one template may be a parameter in another. The stages below follow from the binding
times. They are not tied to any one representation.

## The stages

```text
text ──read──▶ tree ──resolve──▶ system ──analyze(mode)──▶ generic schedule ──instantiate(values)──▶ concrete schedule ──solve(call)──▶ witness
                                    │                                                                     │
                                    └──── contract guards (the signature)        fdl flow validation ─────┘ (a side stage)
```

| # | Stage | Takes | Gives | Its errors are for |
|----|----|----|----|----|
| 1 | **read** | text | the tree of the document | the author |
| 2 | **resolve** | the tree | the purified system, and the contract guards | the author |
| 3 | **analyze** | the system, a mode | the mode's generic schedule, and its mode guards | the template's author |
| 4 | **instantiate** | a generic schedule, parameter values | a concrete schedule | whoever gives the parameter values |
| 5 | **solve** | a concrete schedule, the call's values | a witness and shapes, or a rejection | the caller |

Each stage's output is plain data that can be inspected and serialized. Each stage is also a conformance operation
of its own, so a disagreement between implementations points to one stage.

### 1. read

YAML and S-expression reading, and form: keys, arity, number atoms and reserved names
([`format.md`](format.md)). Nothing at this stage knows what a name refers to.

This stage corresponds to fdl's `parse_template`.

### 2. resolve

- Name resolution, namespaces, `let` order, and the placement of relations.
- Purification: each sub-expression gets its implicit `$n` sym, which turns the contract into a system of
  definitional equations.
- The binding time of each node.
- The syntactic part of the profile check: an operator above the implementation's level is found here, before any
  mode is analyzed.

Resolve also derives the **contract guards**. These are conditions on parameters that every mode needs, because
forward evaluation needs them: for example, a divisor in a `let` that is not zero, or a `div` constant that is
greater than 0. A guard that a declared membership already implies is dropped. The contract guards, with the
parameters' memberships, are published in the template's signature, so a caller sees them before instantiating.

This stage corresponds to fdl's `doc_to_ir` field rules, and to template validity.

### 3. analyze (before parameter binding)

Takes the system and a **mode**: the names bound at call time. Parameters count as *bound* here, because they are
known before any call, but their values are not yet known. So `h_win * tile` is affine in `h_win`, and its
inversion is admissible in L1.

Analysis decides everything that depends only on structure ([#4](https://github.com/crutcher/bunsen-dimsolve/issues/4)):

- the admissible edges, the maximum matching, the Dulmage–Mendelsohn decomposition, and the block order;
- whether the mode is within the implementation's profile;
- whether every determined variable is determined;
- the non-escape rule for latent variables ([#5](https://github.com/crutcher/bunsen-dimsolve/issues/5)).

Analysis gives the **generic schedule**, and the **mode guards**: conditions on parameters that this mode's
inversions need. For example, solving `h_win` from `(* h_win tile)` needs `tile ≠ 0`, while evaluating it forward
does not. The mode guards are published with the mode's analysis result.

An error at this stage holds for every instantiation: "this mode never determines `h`", "`w` escapes", or "beyond
profile".

### 4. instantiate (after parameter binding)

1. Check each parameter value against its membership, then the contract guards.
2. Substitute the values and fold constants.
3. Check the mode guards.
4. Settle what depends on numbers ([#2](https://github.com/crutcher/bunsen-dimsolve/issues/2)): the numeric rank
   and Hermite normal form of each affine block, the congruences that integrality induces on observed nodes
   (`$1 ≡ 2 (mod 32)`), and the existence projections of latent variables.

The result is the **concrete schedule**: a straight-line program of assignments and checks, with no solver left in
it.

**Errors.** Each error names the parameter value it is about, at `$values.<name>`, as fdl does:

- **Refused:** a value fails its membership or a guard.
- **Singular:** a block that is structurally full rank is numerically singular for these values.
- **Vacuous:** no input can be accepted under these values.

An implementation reports vacuity whenever its own profile's machinery proves it: for example, a check over
parameters alone that always fails, or a node whose congruence and bounds leave no value. It never searches in
order to find vacuity. What each level is required to prove is open.

### 5. solve (per call)

Runs the concrete schedule on the call's values: assignments, then checks. The outcome is **accepted** (a witness
and the evaluated shapes) or **rejected** (the failed check, its origin and the value). There is no search, and
the cost is linear in the length of the schedule.

### The side stage: flow validation

fdl validates a flow after its contracts are instantiated, but before any call. One stage's `yields` feeds the
next stage's `accepts` without concrete dims, so this is symbolic matching and propagation
([#6](https://github.com/crutcher/bunsen-dimsolve/issues/6)), with the `symbolic` and `propagate` extensions. Its
results are intermediate structures, such as the stride-interval of each node, or a dim known as a symbolic
expression. A later stage, such as a call, consumes them.

## Rules

1. **Earliest stage.** A check runs, and its error is reported, at the first stage at which every value it reads is
   known. It never runs again after that. A check over constants alone runs at resolve. A check over parameters runs
   at instantiate, never per call.
2. **Refuse, never rescue.** A mode's profile, and whether its variables are determined, are decided at analysis,
   from structure. Instantiation may refuse a mode (a guard fails, or a block is singular), but it never makes
   solvable a mode that analysis rejected. This holds even where a parameter's value would decouple a block. A
   template's author therefore knows its profile without knowing its parameter values.
3. **Modes come from use.** A mode is not declared on the contract. It is the binding pattern of a use, whether
   that use is a call or an intermediate result such as flow validation. Analysis runs on demand, once for each
   (contract, mode). Instantiation runs once for each (instance, mode). Both are cached by those keys. Only the modes
   that are used are ever compiled.
4. **Errors go to their audience.** A stage reports an error to whoever can fix it:
   - a path into the contract, for its author;
   - `$values.<name>`, for whoever instantiates;
   - the call's given values, for the caller.

## Open

- What each level must prove when it checks for vacuity.
- A canonical form for guards, so that published signatures can be compared
  ([#3](https://github.com/crutcher/bunsen-dimsolve/issues/3)).
- Whether instantiation compiles a mode's concrete schedule eagerly, for the modes analyzed so far, or lazily, at
  the mode's first call. Either way, the errors it reports are instantiation's.
