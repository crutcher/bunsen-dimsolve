# Processing Stages

> **Status: draft.** This page sets out the stages from a contract's text to a solve, and what each stage checks.
> It follows fdl's pattern: a template's parameters are fixed once, when it is instantiated, and its shapes are
> given and solved on each call.

## The caller's operations

A caller sees three operations. Each gives its object, or an error.

| Operation | Takes | Gives | Its stages |
|----|----|----|----|
| **compile** | a contract's text | a `ProcessTemplate` | read, resolve, analyze |
| **instantiate** | a `ProcessTemplate`, and parameter values | a `ProcessInstance` | instantiate |
| **invoke** | a `ProcessInstance`, and a `ProcessInvocation`: the values of the accepted shapes | a `ProcessSolution`, a witness and the evaluated shapes; or a rejection | invoke |

The objects share the prefix `Process`, so that they read as one family, and implementations use these names for
them. A one-shot use, such as solving a contract that has no parameters, is the three operations in turn. Each
object keeps what it was made from, so that an error at any stage is reported at a path into the contract or at a
given value (rule 4).

### What a template and an instance hold

A `ProcessTemplate` and a `ProcessInstance` each have a **shared part**, which this page defines and every
implementation holds, and **strategy sections**: the plans of the strategies the compile chose, below, each named
by its strategy, with contents that are the implementation's own ([#23](https://github.com/crutcher/bunsen-dimsolve/issues/23)). Plans and schedules
live in strategy sections, so conformance never compares them.

| Object | Its shared part |
|----|----|
| `ProcessTemplate` | **source:** the contract, as written. **names:** the parameters, variables and syms, and the accepted and yielded shapes with each one's number of dims, as resolve gives them. **signature:** the parameter domain (resolve). **determinacy:** the determinacy conditions (analyze). **target:** the target config, below. |
| `ProcessInstance` | **template:** the `ProcessTemplate` it was instantiated from. **params:** its parameter values, checked against the parameter domain. |

A compile takes a **target config**, so that one compiler can serve runtimes with different limits:

- **strategies:** the strategies the compile may use, each with its restrictions, as an ordered list. A strategy is
  **sufficient** for a contract when it can plan the contract within its restrictions.
- **select:** `first`, the default, keeps one section: that of the first sufficient strategy in list order. `all`
  keeps a section from every sufficient strategy.

A contract for which no listed strategy is sufficient is beyond profile. The list's order is the only preference
this spec knows: it defines no cost model. An implementation may order its lists by its own measurements, or take
`all` and choose among the sections itself. A strategy and the code that runs its plans are built together, so
conformance compares only results and errors, never sections. Rule 5 makes the outcome the same whichever section
runs.

**Where the operations run.** All three may run in one program, as in a pipeline that compiles and instantiates
once and invokes once per row. They may also be split: a compile may emit a section as generated code, or a
template or an instance may be shipped to another platform, which instantiates or invokes it. A section's form,
whether in memory, serialized or generated code, is its strategy's own. Wherever an operation runs, it gives the
same result and the same errors, at the same paths (rule 4), so a section that runs elsewhere keeps what its slow
path needs to report a rejection.

The shared part is what a result reports for compile and instantiate ([`format.md`](format.md), Results), and what
a caller, such as fdl composing a flow, may read without instantiating or invoking.

## Binding times

Every node of a contract's purified system has a **binding time**: the earliest point at which its value is
known.

| Binding time | Its values are known | Examples |
|----|----|----|
| **constant** | from the text | `32`, `(* 8 4)` |
| **parameter** | once a process template is instantiated, then fixed | `tile`, and a `let` sym defined from parameters |
| **call** | on each invocation: the values of the accepted shapes | the dims of `a` |
| **solved** | when the schedule assigns it, on each invocation | `h_win`, solved from `a₁` |

A node's binding time is the latest of its inputs' binding times. Any of a contract's names may be a parameter: a
name that is a constant in one contract may be a parameter in another. The stages below follow from the binding
times. They are not tied to any one representation.

## The stages

```text
text ──read──▶ tree ──resolve──▶ system ──analyze──▶ generic schedule ──instantiate(values)──▶ concrete schedule ──invoke(shapes)──▶ witness
                                    │                                                               │
                                    └──── implied rules (the signature)    fdl flow validation ─────┘ (a side stage)
```

| # | Stage | Takes | Gives | Its errors are for |
|----|----|----|----|----|
| 1 | **read** | text | the tree of the document | the author |
| 2 | **resolve** | the tree | the purified system, and the implied rules | the author |
| 3 | **analyze** | the system | the generic schedule, and its determinacy conditions | the contract's author |
| 4 | **instantiate** | a generic schedule, parameter values | a concrete schedule | whoever gives the parameter values |
| 5 | **invoke** | a concrete schedule, the accepted shapes' values | a witness and shapes, or a rejection | the caller |

Each stage's output is plain data that can be inspected and serialized. Each stage is also a conformance operation
of its own, so a disagreement between implementations points to one stage.

### 1. read

YAML and S-expression reading, and form: keys, arity, number atoms and reserved names
([`format.md`](format.md)). Nothing at this stage knows what a name refers to.

This stage corresponds to fdl's `parse_template`.

### 2. resolve

- Name resolution, namespaces, `let` order, membership forms, the short forms of `if`, and the placement of
  relations.
- Purification: each sub-expression gets its implicit `$n` sym, which turns the contract into a system of
  definitional equations. The dims, the `let` definitions and the equality rules all become equations of the
  system. Memberships, the operators' requirements (below), comparison rules, and any equality rule that analysis
  does not use to assign a value become checks. The `$n` syms and their numbering are each implementation's own:
  no result names one, and conformance never compares them. Every problem, refusal and rejection is reported at a
  written term's path, or at a given value.
- The binding time of each node.
- The syntactic part of the profile check: an operator above the implementation's level is found here, before
  analysis.

Resolve also finds the operators' **requirements**. Some operators put a membership on an operand, such as
`rat_ne_0` on the divisor of `/` ([`format.md`](format.md), Operand memberships). Each such operand, wherever it is
written, gives a requirement:

- **at:** the operand's term path;
- **membership:** the membership the operator puts on it;
- **guards:** the relations under which forward evaluation evaluates the operand for this operator, outermost
  first:
  - each `if` the operand is inside a branch of gives its condition, for the then branch, or its condition negated,
    for the else branch. Negating swaps `=` and `!=`, `<` and `>=`, and `>` and `<=`;
  - the base of `^` is last guarded by `(< k 0)`, with `k` the exponent as written.

Some positions put a membership on a value too, and each gives a requirement with no guards:

- a sym with a declared membership: at its `let` entry, on the sym's name, with that membership;
- a yielded dim: at the dim, on its expression, with `int_ge_1`.

A variable's membership, and an accepted dim's, are on call-time values, and are checked at invoke.

A requirement **applies** when all its guards hold: exactly when forward evaluation evaluates the operand for its
operator. The operand's value must then be in the membership, or the operator has no value. Each requirement is
checked at the latest binding time of its operand and its guards (rule 1). A term is **parameter-time** when its
binding time is constant or parameter.

- **A constant guard** (every term it reads is constant) is decided here, when it has a value: a requirement under
  a false one never applies, and a true one is left out of its guards.
- **Constant:** a requirement whose operand and guards are all constant is checked here. A failure is
  `operand_domain`, at the requirement's `at` ([`format.md`](format.md)).
- **Parameter-time:** a requirement whose operand and guards are parameter-time, and not all constant, is an
  **implied rule**, checked at instantiate. One whose operand is a constant in its membership holds whatever the
  parameters are, and is not one.
- **Call-time:** any other requirement is checked at invoke, when its operand is evaluated.

A requirement is checked only when its operand and its guards have values. When one has none, a requirement inside
it fails, and that is the one reported.

Requirements are written over the terms as written, so a guard may name syms. The parameters an implied rule
**reads** are those its operand and its guards read, through the syms they name.

**Pruning.** The signature leaves out an implied rule that a requirement already **covers** (#47). Requirement A
covers requirement B when:

- their operands print the same ([`format.md`](format.md), Printing);
- every guard of A is a guard of B, compared as printed, so A applies wherever B does;
- A's membership lies within B's, key by key:

| B has | A must have |
|----|----|
| `domain: int` | `domain: int` |
| `ge: q` | `ge: p` with p ≥ q, or `gt: p` with p ≥ q |
| `gt: q` | `gt: p` with p ≥ q, or `ge: p` with p > q |
| `le: q` | `le: p` with p ≤ q, or `lt: p` with p ≤ q |
| `lt: q` | `lt: p` with p ≤ q, or `le: p` with p < q |
| `ne: q` | no member q |
| `mod: m, rem: r` | `mod: m'` with m dividing m', and `rem: r'` with r' ≡ r (mod m) |

Each parameter's membership is a requirement on the parameter's name, with no guards, and each declared requirement
([`format.md`](format.md), Requires) is one as written. The implied rules are taken in the order of `at`, and each is
left out when a parameter's membership, a declared requirement, or an implied rule already kept covers it.
So an exact match is always left out, and of two implied rules that cover each other, the first is kept.

The rule is fixed, so every implementation publishes the same signature. It is not complete: `{domain: int, gt: 0}`
does not cover `{domain: int, ge: 1}` key by key, though the two hold the same values. An implementation may prune
further in its own plans, where conformance never looks, under one law: what it checks accepts exactly the values
the full list accepts. A result made with `prune: false` ([`format.md`](format.md), The document) leaves nothing out.

For example, in `(if (> t 0) (/ 1 t) 0)` with `t` a parameter, the divisor's requirement is `rat_ne_0` at its term
path, under the guard `(> t 0)`. It always holds, so no value of `t` is refused. Under `(if (> t 0) 0 (/ 1 t))` it
is guarded by `(<= t 0)`, and `t = 0` is refused.

Together, these make up the **parameter domain** that the process template's signature publishes, so a caller sees
it before instantiating:

- the parameters' memberships;
- the written rules and the declared requirements over parameters alone;
- the implied rules.

This stage corresponds to fdl's `doc_to_ir` field rules, and to template validity.

### 3. analyze (before parameter binding)

Takes the system. A contract is solved in one direction (rule 3): the names bound at call time are the dims of its
accepted shapes, and the solve gives its yields. Parameters count as *bound* here, because they are known before
any call, but their values are not yet known. So `h_win * tile` is affine in `h_win`, and its
inversion is admissible in L1.

Analysis decides everything that depends only on structure ([#4](https://github.com/crutcher/bunsen-dimsolve/issues/4)):

- the reference determination: which equation defines each variable, in which order, as the level gives it
  ([`levels.md`](levels.md)), and so the block order. From L3, it solves for the quotients and remainders of the
  opened divisions too, with their defining equations ([`levels.md`](levels.md), L3). From L4, it splits
  piecewise terms into cases, each with its own determination and its guards ([`levels.md`](levels.md), L4);
- whether the contract is within the implementation's profile;
- whether the parameters and the accepted shapes determine every determined variable;
- the non-escape rule for latent variables ([#5](https://github.com/crutcher/bunsen-dimsolve/issues/5)).

Analysis gives the **generic schedule**, and its **determinacy conditions**.

An inversion is admitted on the assumption that its equation is one-to-one in the unknown. Where that depends on
parameter values, analysis records the condition, in the form of a requirement (resolve): a membership at a term
path, with its guards. For example, `rat_ne_0` at `tile` to solve `h_win` from `(* h_win tile)`;
`{domain: rat, ne: 1}` at `c` in `c ^ e`; or, when `e`'s sign is not known, `{domain: int, mod: 2, rem: 1}` at `k`
in `e ^ k`. Evaluating an expression needs none of these: they come from solving for a variable, so they are not
rules of the parameter domain. They are published with the analysis result, ordered by `at`, and pruned as implied
rules are (Pruning): a condition is left out when a parameter's membership, a declared requirement, an implied
rule, or a condition kept before it covers it. Where the condition holds of a constant, there is none; where it
fails of one, the inversion is not admitted. Where it reads a call-time value, invoke checks it.

A determinacy condition is not a rule. When one fails, the parameter values break no rule of the parameter domain,
but with them the accepted shapes don't determine every variable.

An error at this stage holds for every instantiation: "the accepted shapes never determine `h`", "`w` escapes", or
"beyond profile". Analysis reports a contract `undetermined` only where structure alone proves it: the variables
it names outnumber the equations that read them ([`levels.md`](levels.md), L1).

### 4. instantiate (after parameter binding)

1. Check the parameter values against the parameter domain: the memberships, in the parameters' name order; the
   written rules over parameters alone, in name order; the declared requirements over parameters alone, in name
   order; then every implied rule, none left out by pruning, in the
   order of their term paths ([`format.md`](format.md), An instance's outcome). The first check that fails is
   reported, so the outcome doesn't depend on pruning. A check whose terms have no value is passed over: an
   implied rule inside them fails, and is reported.
2. Substitute the values and fold constants. From L4, drop each case with a guard over parameters that is false
   ([`levels.md`](levels.md), L4).
3. Check the determinacy conditions, none left out by pruning: the requirements of inversions, and the blocks over
   parameters, which must be nonsingular ([`levels.md`](levels.md), L2), in each case not dropped. When some fail,
   the instance is undetermined: the variables left free are those whose defining equation or block needs a
   condition that fails, and those defined from them, directly or not.
4. Settle what else depends on numbers ([#2](https://github.com/crutcher/bunsen-dimsolve/issues/2)):
   - the value that a quotient must take when its divisor is solved for, where that value is known here: if it is 0,
     the instance is vacuous ([`levels.md`](levels.md), L1). The first such quotient in path order is reported.
     From L4, such a quotient drops its case, and the instance is vacuous when every case is dropped;
   - with `latent`, the existence projections of latent variables, by Hermite normal form, with the congruences that
     integrality induces on observed nodes (`$1 ≡ 2 (mod 32)`).

The result is the **concrete schedule**: assignments and checks, with every block's solve planned. A strategy may
factor a block here, or at each call.

**What can go wrong.** Each outcome points where whoever instantiates can act on it:

- **Refused:** the values are outside the parameter domain: they break a membership, a written rule or an implied
  rule. The refusal is reported at `$values.<name>`, as fdl does, at the written rule, or at the implied rule's
  operand, with its value.
- **Undetermined:** a determinacy condition fails, or a block that is structurally full rank is numerically
  singular. The values are inside the parameter domain, but with them the accepted shapes don't determine every
  variable. The outcome names the variables left free.
- **Vacuous:** no input can be accepted under these values.

An implementation reports vacuity whenever its own profile's machinery proves it: for example, a node whose
residue class and bounds leave it no value once the parameters are known. It never searches in
order to find vacuity. What each level is required to prove is open.

### 5. invoke (per call)

Runs the concrete schedule on the invocation's values: assignments, then checks. The outcome is **accepted** (the
process solution: a witness and the evaluated shapes) or **rejected** (its failures, below). There is no search,
and the cost is linear in the length of the schedule (rule 5). From L4, the concrete schedule holds a schedule for
each case, and every one runs: the outcome is the one case that holds, or a rejection
([`levels.md`](levels.md), L4).

**Which failures are reported.** Whether an invocation is accepted does not depend on the schedule: every
equation and every membership is checked, in whatever order. Which failures a rejection reports is fixed by the
dependencies between values, so it does not depend on the schedule either.

The **reference determination** assigns each variable from one defining equation, as the level gives it
([`levels.md`](levels.md)). Each accepted dim and each equality rule that defines no variable is an `equality`
check. Each value is then computed from the values it reads: a variable from its defining equation, a sym from its
definition, a yielded dim from its expression, and a sub-expression from its arguments. The given dims are the
inputs. A variable defined by inversion reads the equation's other side and every other operand on the way down
to it. A term of an opened division takes its value from the division's quotient or remainder, not from its dividend
([`levels.md`](levels.md), L3).

- A value is **tainted** when it fails its own membership (a variable's, a sym's, or a dim's implicit one), when
  an operand of its operator fails a requirement (a `membership` failure at the operand's term path), when it is
  a variable whose inversion fails a requirement checked at the call (a `membership` failure at the operand, or
  at the quotient), when it is a quotient or a remainder outside its range (a `membership` failure at its term:
  [`levels.md`](levels.md), L3), or when it reads a tainted value. Otherwise it is **clean**. A failed requirement taints the operator's value, not the
  operand's. An `equality` check, a rule or a declared requirement taints nothing: no value is computed from it.
- A failure is **on the boundary** when every value it reads is clean. A rejection reports every failure on the
  boundary, and no other: a failure that reads a tainted value follows from one already reported.

For example, with `accepts: {x: [b, b, n]}` and the given `x: [2, 3, 0]`, `b := x₀` and `n := x₂`. `x₂` fails
the implicit membership of dims, and reads only a given value, so it is reported, and `n` is tainted. `x₁` is
checked against `b`, which is clean, so its `equality` is reported too, with the value `2`. `n`'s own membership
reads the tainted `x₂`, so it is not.

A strategy may check in its own order and, after a failure, work out the boundary from the dependencies: a
rejection is the slow path, and an accepted invocation never pays for it. A check that reads only constants and
parameters is not among these: it ran at resolve or at instantiate (rule 1).

### The side stage: flow validation

fdl validates a flow after its contracts are instantiated, but before any call. One stage's `yields` feeds the
next stage's `accepts` without concrete dims, so this is symbolic matching and propagation
([#6](https://github.com/crutcher/bunsen-dimsolve/issues/6)), with the `symbolic` and `propagate` extensions. It is
still a forward solve: each stage's accepted shapes are bound, only less concretely. Its results are intermediate
structures, such as the stride-interval of each node, or a dim known as a symbolic expression. A later stage, such
as an invocation, consumes them.

## Rules

1. **Earliest stage.** A check runs, and its error is reported, at the first stage at which every value it reads is
   known. It never runs again after that. A check over constants alone runs at resolve. A check over parameters runs
   at instantiate, never per call.
2. **Refuse, never rescue.** A contract's profile, and whether the accepted shapes determine its variables, are
   decided at analysis, from structure. Instantiation may refuse values, or find them undetermined, but it never
   makes solvable a contract that analysis rejected. This holds even where a parameter's value would decouple a
   block. A contract's author therefore knows its profile without knowing its parameter values.
3. **Forward only.** A contract is solved from its parameters and the values of its accepted shapes to its
   yields, never the reverse. Those are its only inputs: every variable that is not latent is determined by them,
   and a later kind of input, such as a numeric field of an input column, will be read from the accepted values
   too. A use whose inputs are only partly known, such as flow validation, is still forward. Analysis runs once for
   each contract, and instantiation once for each instance.
4. **Errors go to their audience.** A stage reports an error to whoever can fix it:
   - a path into the contract, for its author;
   - `$values.<name>`, or an implied rule's `at` with the value that reached it, for whoever instantiates;
   - the call's given values, for the caller.
5. **Plan, then run.** Planning, at analyze and instantiate, is where the complexity of solving lives. Invoke only
   runs a plan, and is kept as simple and as fast as possible:
   - It runs assignments and checks. Where a level inverts by case split, it tries a fixed set of branches, each
     planned ahead, against their guards.
   - It never searches. Where a block is factored, once at instantiate or at each call, is the strategy's choice
     ([#23](https://github.com/crutcher/bunsen-dimsolve/issues/23)): a plain elimination at each call is a
     reference for faster strategies, and gives the same outcomes.
   - An implementation always takes the two phases, even when it keeps no strategy section: it plans first, then
     runs the plan. A strategy section is a plan made ahead of time, and replaces only the planning. The outcome is
     the same either way.

## Open

- What each level must prove when it checks for vacuity.
- The shared part's serialized form, for shipping a template or an instance between platforms.
- Whether instantiation compiles the concrete schedule eagerly, or lazily, at the first invocation. Either way, the
  errors it reports are instantiation's.
