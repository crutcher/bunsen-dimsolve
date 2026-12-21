# Problem and Result Format

> **Status: draft.** This format is for exchange and conformance. It doesn't depend on any implementation's
> internal representation, and it is not the surface syntax of bunsen's contracts.

A **problem** is made of:

- a contract;
- the **instances** that give the contract's parameters their values;
- one or more **modes**;
- the **cases** to solve under each mode.

A **result** is what an implementation gives for a problem under its profile, stage by stage
([`stages.md`](stages.md)). Both are YAML documents. Inside them, expressions are written as S-expression text.

The document structure is read by each language's YAML library. The only parser an implementation writes is the
S-expression reader. It has no precedence rules, because every operation is a parenthesized list.

## Reading YAML

Problem and result documents follow the YAML rules of fdl's conformance corpus:

- the YAML 1.2 core schema, and only the core tags;
- a key written twice is refused;
- an integer is within ±(2⁵³ − 1);
- anchors and aliases are allowed.

A key that this page doesn't describe is refused.

A YAML 1.1 reader gets some of these wrong. Read with a YAML 1.2 reader, or one configured to these rules.

## Numbers

Values are exact rationals ([#2](https://github.com/crutcher/bunsen-dimsolve/issues/2)). A number is written as a
**number atom**:

```
number   := '-'? natural ('/' positive)?
natural  := '0' | positive
positive := [1-9] [0-9]*
```

For example: `0`, `12`, `-3`, `3/2`, `-129/32`.

- A number atom may be unreduced, so `6/4` is `3/2`. A result always writes it reduced, and writes a whole number
  without a denominator.
- A leading zero is refused, so `007` is not a number.
- There are no decimal fractions and no exponents.

In a YAML position that takes a number, write either:

- a YAML integer, `10`, or
- a YAML string holding a number atom, `3/2` or `"123456789012345678901"`.

A YAML float (`1.5`) is refused. YAML 1.2 reads an unquoted `3/2` as a string, so it needs no quotes. A number
beyond ±(2⁵³ − 1) is quoted.

## Expressions

### Syntax

```
expr     := atom | '(' operator expr+ ')'
atom     := number | name
name     := [A-Za-z_] [A-Za-z0-9_]*
relation := '(' relational expr expr ')'
```

**Tokens.**

- Tokens are `(`, `)`, and maximal runs of any other characters, separated by whitespace.
- The first token of a list is its operator.
- Every other token is a number atom or a name.
- A token that is none of these is refused.

**Writing expressions in YAML.**

- An expression is S-expression text, held in a YAML string.
- An expression that is a single number may also be a YAML integer.
- In a flow list (`[b, (* c 8)]`) an expression needs no quotes. S-expressions never contain `,`, `[`, `]`, `{`
  or `}`, and they start with `(`, a name or a number.
- Quote an expression that contains `#` or `: `.

**Reserved names.** A name may not be:

- an operator word: `neg`, `div`, `mod`, `floor`, `ceil`, `min`, `max`, `abs`, `if`;
- a word that a YAML reader may read as something other than a string, in any letter case: `true`, `false`
  and `null`, which YAML 1.2 reads so, and `yes`, `no`, `on` and `off`, which YAML 1.1 readers do. The words
  are reserved so that a problem reads the same with either. YAML 1.1 also lists `y` and `n`, but they are left
  free, because `n` is a common dim name, and most YAML 1.1 readers in use treat both as strings;
- a name starting with `$`, which is reserved for the implicit syms that purification introduces.

### Operators

Each operator's meaning, and the conditions under which it can be inverted, are set by
[#3](https://github.com/crutcher/bunsen-dimsolve/issues/3). The level that admits each one is set by
[`levels.md`](levels.md). The format fixes only their spelling and their arity:

| Operator | Arity | Meaning | Level |
|----|----|----|----|
| `+` | ≥ 2 | Sum of all its arguments | L0 |
| `*` | ≥ 2 | Product of all its arguments | L0 |
| `-` | 2 | Difference | L0 |
| `neg` | 1 | Negation | L0 |
| `/` | 2 | Exact division | L0 |
| `div`, `mod` | 2 | Floored quotient and remainder | L3 |
| `floor`, `ceil` | 1 | Rounding to an integer | L3 |
| `min`, `max` | ≥ 2 | Least and greatest of its arguments | L4 |
| `abs` | 1 | Absolute value | L4 |
| `if` | 3 | `(if relation then else)` | L4 |
| `^` | 2 | Power | L5 |

`+` and `*` are the group sum and the group product. `(+ a b c)` is one node with three arguments, not a chain of
binary nodes. There is no empty or one-argument form.

**Relations** compare two expressions. They are not values, so they may appear only as a rule (`rules`), or as the
first argument of `if`:

| Relation | Level |
|----|----|
| `=` | L0 |
| `<`, `<=`, `>`, `>=` | L4 |

A problem that uses an operator or a relation above an implementation's level is *beyond profile*. It is not an
invalid problem.

## Problems

The running example of [#1](https://github.com/crutcher/bunsen-dimsolve/issues/1), with `tile` as a template
parameter, under two instances and three modes:

```yaml
contract:
  params:
    tile:  {domain: int, ge: 1}
  for_some:
    b:     {domain: int, ge: 1}
    h_win: {domain: int, ge: 1}
    w_win: {domain: int, ge: 1}
    c:     {domain: int, ge: 1}
  accepts:
    a: [b, (+ (* h_win tile) 2), (+ (* w_win tile) 2), c]
  yields:
    b: [b, h_win, w_win, (* c 8)]
instances:
  tile_32: {tile: 32}
  tile_0:  {tile: 0}
modes:
  forward:
    bound: {shapes: [a]}
    cases:
      tiles_evenly:     {instance: tile_32, shapes: {a: [10, 130, 66, 3]}}
      height_not_tiled: {instance: tile_32, shapes: {a: [10, 131, 66, 3]}}
      no_tile:          {instance: tile_0,  shapes: {a: [10, 130, 66, 3]}}
  backward:
    bound: {shapes: [b]}
    cases:
      channels_divide:  {instance: tile_32, shapes: {b: [10, 4, 2, 24]}}
      channels_split:   {instance: tile_32, shapes: {b: [10, 4, 2, 20]}}
  variables_known:
    bound: {variables: [b, h_win, w_win, c]}
    cases:
      small: {instance: tile_32, variables: {b: 1, h_win: 1, w_win: 1, c: 1}}
```

A contract with no parameters has no `instances`, and its cases have no `instance`. Writing `let: {tile: 32}` in
place of the parameter gives the same solves, with `tile` fixed in the contract.

### `contract`

| Key | Holds |
|----|----|
| `params` | Optional. A map from each template parameter's name to its membership. A parameter is bound by instantiation, never by a mode. |
| `for_some` | A map from each variable's name to its membership. Required. |
| `let` | Optional. An ordered map from a sym's name to its definition, below. Each definition's expression uses only parameters, variables and earlier syms. |
| `rules` | Optional. A map from a rule's name to a relation that must hold, below. |
| `accepts`, `yields` | Maps from a shape's name to its list of dim expressions. At least one shape is required, across both; with none, the problem is `missing_key`, at `contract.accepts`. |

**Namespaces.**

- Parameters, variables and syms share one namespace, which expressions refer to.
- Shape names form a second namespace, never referred to by an expression. A shape and a variable may share a
  name, as `b` does in the example.
- A shape name is used once, across `accepts` and `yields`.

**Dims.** Each dim is an expression. A dim position is implicitly a member of ℤ ∩ [1, ∞), whatever its
expression.

**Definitions.** A `let` entry names an internal node of the system. It is written in one of two ways:

- as its expression alone: `tile2: (* tile 2)`;
- as a map with `be`, its expression, together with the keys of a membership (below), which constrain the sym's
  value to a class and a range: `window: {be: (* h_win w_win), domain: int, le: 4096}`.

A sym's membership must hold, like a variable's. Where a variable's membership is a check on a value the schedule
assigns, a sym's membership is a check on a value the schedule evaluates. Both are checked at the earliest stage
that has the value ([`stages.md`](stages.md), rule 1). The solver may also use a sym's membership as it uses a
variable's: as an integrality or congruence condition on the nodes the sym is defined from.

**Rules.** A rule is a named relation between two expressions, which must hold:

```yaml
rules:
  square_windows: (= h_win w_win)
  fits_cache:     (<= (* h_win w_win c) 65536)
```

- An **equality rule** is an equation of the system, like a dim's or a definition's. The schedule may use it to
  determine an unknown, if analysis matches it to one. Otherwise, it is a check.
- An **ordering rule** (`<`, `<=`, `>`, `>=`) is a check. Whether a level may use it to bound a solve is
  [`levels.md`](levels.md)'s.
- A rule is checked at the earliest stage that has the values it reads. A rule over parameters alone is checked when
  the template is instantiated, and is part of the template's signature ([`stages.md`](stages.md)).

**Membership.** A membership is a map:

| Key | Holds |
|----|----|
| `domain` | `int` or `rat`. Required. |
| `ge`, `gt` | Optional, at most one of the two: a lower bound, inclusive or exclusive. A number. |
| `le`, `lt` | Optional, at most one of the two: an upper bound, inclusive or exclusive. A number. |
| `mod`, `rem` | Optional, only with `domain: int`: a residue class. The value is `rem` modulo `mod`. `mod` is an integer ≥ 1, and `rem` is an integer with 0 ≤ `rem` < `mod`, default 0. Together with the bounds, it gives a stride-interval ([#6](https://github.com/crutcher/bunsen-dimsolve/issues/6)). |
| `latent` | Optional, `for_some` only, default `false`. With `true`, the variable is latent ([#5](https://github.com/crutcher/bunsen-dimsolve/issues/5)), which needs the `latent` extension. |

A membership holds a class (its `domain`, and its residue class if it has one) and a range in that class (its
bounds). Parameters, variables and syms all take one. For example, `{domain: int, ge: 1, mod: 32, rem: 2}` is
{2 + 32k : k ∈ ℤ} ∩ [1, ∞), so it is {2, 34, 66, …}.

### `instances`

A map from an instance's name to its parameter values: `{name: number}`, giving every parameter, and nothing
else. It is present exactly when the contract has `params`; otherwise the problem is `given_mismatch`, at
`instances`.

### `modes`

A mode is not part of the contract: it is the binding pattern of a use ([`stages.md`](stages.md), rule 3). A
problem names the modes it exercises, in a map from a mode's name to the keys below. `modes` is optional: a
problem with none asks only whether the contract is valid, and whether its instances can be instantiated.

| Key | Holds |
|----|----|
| `bound` | `{shapes?: [names], variables?: [names]}`: what the mode binds at call time. Whole shapes only, and never a parameter. |
| `cases` | Optional. A map from a case's id (snake_case) to its given values: `{instance?: name, shapes?: {name: [numbers]}, variables?: {name: number}}`. |

**Given values.**

- A case's given values bind exactly the mode's `bound` names.
- A shape is given with as many dims as the contract declares for it.
- A case names its `instance` exactly when the problem has `instances`.

A mode with no cases asks only the static questions: whether the contract can be solved under that mode, and
whether each instance can be instantiated under it.

### Paths

A problem's diagnostics point into it by **path**.

- **Document path.** Keys joined by `.`, and list items as `[i]`. For example, `contract.accepts.a[1]` and
  `contract.for_some.h_win`.
- **Parameter value path.** `$values.<name>` is a parameter's value, in the instance whose result reports it, as
  fdl writes a caller's values.
- **Term path.** A path to a sub-expression adds `/i` for each step into a list. `i` is the index of an
  argument, counted from 0, with the operator not counted. In `contract.accepts.a[1]`, which holds
  `(+ (* h_win tile) 2)`:
  - `contract.accepts.a[1]/0` is `(* h_win tile)`;
  - `contract.accepts.a[1]/0/1` is `tile`.
- **The whole document** is `(root)`.

### Reading a problem

Every place in a problem is one of these **positions**, and what it may hold is fixed:

| Position | Where | Holds | Otherwise |
|----|----|----|----|
| **expression** | a dim; a `let` entry's expression or its `be`; a rule | S-expression text in a YAML string, or a YAML integer | a bool or a null: `reserved_name`; a float: `syntax`; a list or a map: `wrong_kind` |
| **number** | a membership's bounds, `mod` and `rem`; an instance's values; a case's given values | a YAML integer, or a number atom in a YAML string | `not_a_number` |
| **name** | the keys of `params`, `for_some`, `let`, `rules`, `accepts`, `yields`, `instances`, `modes`, `cases`, and of given values; the items of `bound`'s lists; a case's `instance` | a YAML string that is a `name` (Expressions, Syntax) | a reserved word, or a bool or a null: `reserved_name`; anything else: `syntax` |
| **word** | `domain`; `latent` | `int` or `rat`; a YAML bool | the wrong YAML kind: `wrong_kind`; another word: `membership_form` |
| **map** or **list** | everything else | the keys and items this page gives it | the wrong YAML kind: `wrong_kind`; a key this page doesn't give: `unknown_key`; a required key absent: `missing_key`, at the absent key's path |

Every name, not only the names that expressions refer to, follows the `name` grammar and the reserved-word rule, so
that a YAML 1.1 reader reads the same keys.

**In an expression:**

- Text that is not one S-expression is `syntax`, at the expression's path.
- A token that is neither a number atom nor a name is `syntax`, at its term path.
- A list whose first item is not an operator or a relation is `syntax`, at the list's term path.
- An operator or a relation with the wrong number of arguments is `arity`, at the list's term path.
- A reserved word as an argument is `reserved_name`, at its term path.

**Which problems are reported.**

- Read reports `yaml`, `wrong_kind`, `unknown_key`, `missing_key`, `syntax`, `not_a_number`, `reserved_name` and
  `arity`. Resolve reports the other codes.
- A problem is reported by the first stage that has any: when read reports problems, resolve does not run.
- Read checks every position. It looks no further into a position that has a problem: there is no `unknown_key`
  inside a list given in place of a map, and no `arity` inside text that is not an S-expression.
- `yaml` is reported alone, at `(root)`. A YAML key written twice is `yaml`.
- Problems are ordered by `at`, compared as text by code point, and then by `code`. The same problem is reported
  once.

### Resolving a problem

Resolve runs on a problem that read has no problem with, and checks all of the following. Each problem is reported
at the path given. The **expression namespace** is the names of `params`, `for_some` and `let`, taken in that
order; the **shape namespace** is the names of `accepts` and then `yields`.

| Code | Reported for | At |
|----|----|----|
| `duplicate_name` | a name already defined earlier in its namespace, in the order above; an item that repeats an earlier item of the same `bound` list | the later entry, or the later item |
| `unknown_name` | a name in an expression that the expression namespace doesn't define | its term path |
| | an item of `bound.shapes` that is not a shape; an item of `bound.variables` that is neither a variable nor a parameter (a sym is not a variable) | the item |
| | a case's `instance` that is not an instance | the case's `instance` |
| `let_order` | a name in a `let` expression that is its own sym or a later one | its term path |
| `relation_position` | a rule whose expression is not a relation | the rule |
| | a relation that is neither a rule's whole expression nor the first argument of an `if` | its term path |
| | an `if` whose first argument is not a relation | the argument's term path |
| `membership_form` | a `domain` other than `int` or `rat` | the `domain` key |
| | `gt` with `ge`; `lt` with `le` | the `gt` or `lt` key |
| | `mod` or `rem` with `domain: rat`; `mod` other than an integer ≥ 1; `rem` without `mod`, or other than an integer in [0, `mod`) | the `mod` or `rem` key |
| | `latent` outside `for_some` | the `latent` key |
| `parameter_in_mode` | an item of `bound.variables` that is a parameter | the item |
| `given_mismatch` | `instances` without `params`, or `params` without `instances` | `instances` |
| | an instance that lacks a parameter | the instance |
| | an instance's value for a name that is not a parameter | the value |
| | a case that names an `instance` when the problem has no instances | the case's `instance` |
| | a case that names no `instance` when the problem has instances; a case that doesn't give a name its mode binds | the case |
| | a case's given shape or variable that its mode doesn't bind; a given shape with a number of dims other than its declaration's | the given shape or variable |
| `division_by_zero` | a `/`, `div` or `mod` whose divisor is constant and zero; a `^` whose base is constant and zero, and whose exponent is a constant negative integer | the operator's term path |

- A name that is defined twice refers to its first definition.
- A **constant** is a number, an expression of constants alone, or a sym whose definition is a constant. A division
  by zero among constants is reported wherever it is written, even in an `if` branch that no input takes, and
  whatever the dividend.
- A membership whose `domain` is not `int` or `rat` is not checked for the rules that depend on its domain: those
  of `mod` and `rem`.

## Results

A result follows the stages ([`stages.md`](stages.md)):

| Part | Stage |
|----|----|
| `outcome`, `problems` | read and resolve |
| `signature` | resolve |
| `instances` | instantiate: the checks shared by every mode |
| a mode's `outcome`, `determinacy`, `free`, `needs` | analyze |
| a mode's `instances` | instantiate: that mode's determinacy |
| a mode's `cases` | solve |

The result of the problem above, under `L1`:

```yaml
profile: {level: L1, extensions: []}
outcome: valid
signature:
  params: {tile: {domain: int, ge: 1}}
  rules: []
  implied: []
instances:
  tile_32: {outcome: instantiated}
  tile_0:
    outcome: refused
    check: membership
    at: $values.tile
    value: 0
modes:
  forward:
    outcome: solvable
    determinacy: []
    instances:
      tile_32: {outcome: instantiated}
    cases:
      tiles_evenly:
        outcome: accepted
        witness: {b: 10, h_win: 4, w_win: 2, c: 3}
        shapes: {a: [10, 130, 66, 3], b: [10, 4, 2, 24]}
      height_not_tiled:
        outcome: rejected
        check: membership
        at: contract.for_some.h_win
        value: 129/32
      no_tile:
        outcome: not_run
  backward:
    outcome: solvable
    determinacy: []
    instances:
      tile_32: {outcome: instantiated}
    cases:
      channels_divide:
        outcome: accepted
        witness: {b: 10, h_win: 4, w_win: 2, c: 3}
        shapes: {a: [10, 130, 66, 3], b: [10, 4, 2, 24]}
      channels_split:
        outcome: rejected
        check: membership
        at: contract.for_some.c
        value: 5/2
  variables_known:
    outcome: solvable
    determinacy: []
    instances:
      tile_32: {outcome: instantiated}
    cases:
      small:
        outcome: accepted
        witness: {b: 1, h_win: 1, w_win: 1, c: 1}
        shapes: {a: [1, 34, 34, 1], b: [1, 1, 1, 8]}
```

**Notes on this result.**

- `tile_0` is refused once, when it is instantiated, against `tile`'s membership. No mode sees it, and its case is
  not run.
- `forward`'s inversion of `(* h_win tile)` is one-to-one only when `tile ≠ 0`. `tile`'s membership already
  implies that, so `determinacy` is empty. With `tile: {domain: int}`, `forward` would publish `tile ≠ 0` as a
  determinacy condition, and `variables_known`, which only evaluates forward, would not. Under `tile_0` that
  condition fails, and `forward` is `undetermined` for that instance, with `free: [h_win, w_win]`. The value `0` is
  not refused: with it, the contract still means something, but this mode doesn't determine `h_win`.
- Under `L0`, `forward` and `backward` would both be `beyond_profile`, because each one needs an inversion. Only
  `variables_known` would be `solvable`.

### The document

| Key | Holds |
|----|----|
| `profile` | `{level, extensions}`: the profile the result was made under. |
| `outcome` | `valid`, or `invalid`: the problem breaks a rule of this page. |
| `problems` | Present only when `invalid`. Each problem is `{at, code}`, ordered by `at` and then by `code`. |
| `signature` | Present only when `valid`. The parameters' domain: `params`, each parameter's membership as declared; `rules`, the names of the written rules over parameters alone, sorted; `implied`, the implied rules, as relations ([`stages.md`](stages.md), resolve). |
| `instances` | Present only when `valid` and the problem has instances. One instance outcome for each instance. |
| `modes` | Present only when `valid`. One entry for each of the problem's modes. |

`implied` and `determinacy` are for information only, and are not compared, until relations have a canonical form
([`stages.md`](stages.md), Open).

**Problem codes:**

| Code | Meaning |
|----|----|
| `yaml` | The document can't be read as YAML. |
| `wrong_kind` | A YAML node of the wrong kind: a list, a map or a scalar where another is needed. |
| `unknown_key` | A key that this page doesn't describe. |
| `missing_key` | A required key is absent. |
| `syntax` | Malformed S-expression text, or a name position that does not hold a name. |
| `not_a_number` | A number position holds something else. |
| `reserved_name` | A name that may not be used. |
| `unknown_name` | A name that is never defined, including a case's unknown `instance`. |
| `duplicate_name` | A name defined more than once in its namespace. |
| `arity` | An operator with the wrong number of arguments. |
| `relation_position` | A relation where a value is needed, or a value where a relation is needed. |
| `let_order` | A `let` expression that uses a later sym, or itself. |
| `membership_form` | A membership that breaks its own rules: a `domain` other than `int` or `rat`; both `ge` and `gt`, or both `le` and `lt`; `mod` without `domain: int`; `mod` other than an integer ≥ 1; `rem` other than an integer in [0, `mod`); `latent` outside `for_some`. |
| `parameter_in_mode` | A mode's `bound` names a parameter. |
| `given_mismatch` | Given values that don't match what they give: `instances` without `params`, or `params` without `instances`; an instance that doesn't give exactly the parameters; a case that doesn't bind exactly its mode's names, or that names an `instance` when there are none, or names none when there are some; a shape given with the wrong number of dims. |
| `division_by_zero` | A division by zero among constants alone. |

### An instance's outcome

At the top level, `instances` holds the checks that every mode shares:

| Outcome | Holds |
|----|----|
| `instantiated` | Nothing more. |
| `refused` | `check`, `at` and `value`. `check` is `membership`, at `$values.<name>`; `rule`, a written rule over parameters, at `contract.rules.<name>`, with no `value`; or `implied`, at `$values.<name>` of the first parameter it reads, in name order, with `rule`, the relation, for information only. |
| `vacuous` | No input can be accepted ([`stages.md`](stages.md), instantiate). `at?` is for information only. |

A mode's `instances` holds one entry for each instance that is `instantiated` at the top level:

| Outcome | Holds |
|----|----|
| `instantiated` | Nothing more. |
| `undetermined` | `free`, sorted: the determined variables that this mode leaves free under these values. Either a determinacy condition fails, or a block that is structurally full rank is numerically singular. The values are not refused: another mode may still be determined under them. |

### A mode's outcome

| Outcome | Holds |
|----|----|
| `solvable` | `determinacy`: the mode's determinacy conditions. `instances`: an instance outcome for each instance. `cases`: one result for each of the mode's cases. |
| `undetermined` | `free`: the determined variables that the mode leaves free, sorted. |
| `beyond_profile` | `needs?` (`{level, extensions}`) and `at?` (a path). Both are for information only, and are not compared. |

An L0 implementation can't tell an undetermined mode from one that needs inversion, so it reports both as
`beyond_profile` ([`levels.md`](levels.md), L0).

### A case's outcome

| Outcome | Holds |
|----|----|
| `accepted` | `witness`: every determined variable's value, and no latent variable's value. `shapes`: every shape, evaluated. |
| `rejected` | `check`, `at` and `value`, below. |
| `not_run` | Nothing more. The case's instance was not `instantiated` at the top level, or is `undetermined` for this mode. |

A rejection reports a single failure:

| Key | Holds |
|----|----|
| `check` | `membership` (a variable's or a sym's declared membership, or a dim's implicit one), `equality` (two values of one node disagree), `rule` (a rule is false), or `division_by_zero`. |
| `at` | The path of the constraint that failed: the variable's `for_some` entry, the sym's `let` entry, the dim, or the rule. |
| `value` | The value that failed it. It is absent for `rule`. |

Which failure is reported first depends on the schedule order, which
[#4](https://github.com/crutcher/bunsen-dimsolve/issues/4) has yet to fix. Until it does, write each case that
expects a rejection so that only one check can fail.

## Comparing results

Two results are compared by structure:

- numbers by their value, so `10`, `"10"` and `"20/2"` are equal;
- maps by their keys, whatever their order;
- lists in order;
- everything else exactly.

Fields that this page marks as for information only are skipped. An implementation may add its own messages or
detail under keys starting with `x_`. They are skipped too.

## Examples

[`examples/all-features.yaml`](examples/all-features.yaml) uses every feature of this page in one problem, and
[`examples/all-features.result.yaml`](examples/all-features.result.yaml) is its result under `L5 + latent`.

## Not covered yet

- **Partly bound shapes**, where only some of a shape's dims are given, and symbolic given values
  ([#6](https://github.com/crutcher/bunsen-dimsolve/issues/6)).
- **Rank variables and ellipsis dims.**
- **Conformance metadata**: the profile a case needs, and where expected results are stored. These belong to the
  conformance corpus.
