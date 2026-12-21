# Problem and Result Format

> **Status: draft.** This format is for exchange and conformance. It doesn't depend on any implementation's
> internal representation, and it is not the surface syntax of bunsen's contracts.

A **problem** is a contract, together with one or more **modes** and the **cases** to solve under each mode. A
**result** is what an implementation gives for a problem under its profile. Both are YAML documents. Inside them,
expressions are written as S-expression text.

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
- a word that YAML 1.2 reads as something other than a string: `true`, `false`, `null`;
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

**Relations** compare two expressions. They are not values, so they may appear only as an item of `such_that`, or
as the first argument of `if`:

| Relation | Level |
|----|----|
| `=` | L0 |
| `<`, `<=`, `>`, `>=` | L4 |

A problem that uses an operator or a relation above an implementation's level is *beyond profile*. It is not an
invalid problem.

## Problems

The running example of [#1](https://github.com/crutcher/bunsen-dimsolve/issues/1), under three modes:

```yaml
contract:
  for_some:
    b:     {domain: int, ge: 1}
    h_win: {domain: int, ge: 1}
    w_win: {domain: int, ge: 1}
    c:     {domain: int, ge: 1}
  let:
    tile: 32
  accepts:
    a: [b, (+ (* h_win tile) 2), (+ (* w_win tile) 2), c]
  yields:
    b: [b, h_win, w_win, (* c 8)]
modes:
  forward:
    bound: {shapes: [a]}
    cases:
      tiles_evenly:     {shapes: {a: [10, 130, 66, 3]}}
      height_not_tiled: {shapes: {a: [10, 131, 66, 3]}}
  backward:
    bound: {shapes: [b]}
    cases:
      channels_divide:  {shapes: {b: [10, 4, 2, 24]}}
      channels_split:   {shapes: {b: [10, 4, 2, 20]}}
  variables_known:
    bound: {variables: [b, h_win, w_win, c]}
    cases:
      small: {variables: {b: 1, h_win: 1, w_win: 1, c: 1}}
```

### `contract`

| Key | Holds |
|----|----|
| `for_some` | A map from each variable's name to its membership. Required. |
| `let` | Optional. An ordered map from a sym's name to its expression. Each expression uses only variables and earlier syms. |
| `such_that` | Optional. A list of relations, each a side condition. |
| `accepts`, `yields` | Maps from a shape's name to its list of dim expressions. At least one shape is required, across both. |

**Namespaces.**

- Variables and syms share one namespace, which expressions refer to.
- Shape names form a second namespace, never referred to by an expression. A shape and a variable may share a
  name, as `b` does in the example.
- A shape name is used once, across `accepts` and `yields`.

**Dims.** Each dim is an expression. A dim position is implicitly a member of ℤ ∩ [1, ∞), whatever its
expression.

**Membership.** A membership is a map:

| Key | Holds |
|----|----|
| `domain` | `int` or `rat`. Required. |
| `ge`, `gt` | Optional, at most one of the two: a lower bound, inclusive or exclusive. A number. |
| `le`, `lt` | Optional, at most one of the two: an upper bound, inclusive or exclusive. A number. |
| `latent` | Optional, default `false`. With `true`, the variable is latent ([#5](https://github.com/crutcher/bunsen-dimsolve/issues/5)), which needs the `latent` extension. |

### `modes`

A map from a mode's name to:

| Key | Holds |
|----|----|
| `bound` | `{shapes?: [names], variables?: [names]}`: what the mode binds from outside. Whole shapes only. |
| `cases` | Optional. A map from a case's id (snake_case) to its given values: `{shapes?: {name: [numbers]}, variables?: {name: number}}`. |

A case's given values bind exactly the mode's `bound` names. A shape is given with as many dims as the contract
declares for it. A mode with no cases asks only the static question: whether the contract can be solved under that
mode.

### Paths

A problem's diagnostics point into it by **path**.

- **Document path.** Keys joined by `.`, and list items as `[i]`. For example, `contract.accepts.a[1]` and
  `contract.for_some.h_win`.
- **Term path.** A path to a sub-expression adds `/i` for each step into a list. `i` is the index of an
  argument, counted from 0, with the operator not counted. In `contract.accepts.a[1]`, which holds
  `(+ (* h_win tile) 2)`:
  - `contract.accepts.a[1]/0` is `(* h_win tile)`;
  - `contract.accepts.a[1]/0/1` is `tile`.

## Results

The result of the problem above, under `L1`:

```yaml
profile: {level: L1, extensions: []}
outcome: valid
modes:
  forward:
    outcome: solvable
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
  backward:
    outcome: solvable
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
    cases:
      small:
        outcome: accepted
        witness: {b: 1, h_win: 1, w_win: 1, c: 1}
        shapes: {a: [1, 34, 34, 1], b: [1, 1, 1, 8]}
```

Under `L0`, `forward` and `backward` would both be `beyond_profile`, because each one needs an inversion. Only
`variables_known` would be `solvable`.

### The document

| Key | Holds |
|----|----|
| `profile` | `{level, extensions}`: the profile the result was made under. |
| `outcome` | `valid`, or `invalid`: the problem breaks a rule of this page. |
| `problems` | Present only when `invalid`. Each problem is `{at, code}`, ordered by `at` and then by `code`. |
| `modes` | Present only when `valid`. One entry for each of the problem's modes. |

**Problem codes:**

| Code | Meaning |
|----|----|
| `yaml` | The document can't be read as YAML. |
| `unknown_key` | A key that this page doesn't describe. |
| `missing_key` | A required key is absent. |
| `syntax` | Malformed S-expression text. |
| `not_a_number` | A number position holds something else. |
| `reserved_name` | A name that may not be used. |
| `unknown_name` | A name that is never defined. |
| `duplicate_name` | A name defined more than once in its namespace. |
| `arity` | An operator with the wrong number of arguments. |
| `relation_position` | A relation where a value is needed, or a value where a relation is needed. |
| `let_order` | A `let` expression that uses a later sym, or itself. |
| `given_mismatch` | A case that doesn't bind exactly its mode's names, or gives a shape the wrong number of dims. |

### A mode's outcome

| Outcome | Holds |
|----|----|
| `solvable` | `cases`: one result for each of the mode's cases. |
| `undetermined` | `free`: the determined variables that the mode leaves free, sorted. |
| `beyond_profile` | `needs?` (`{level, extensions}`) and `at?` (a path). Both are for information only, and are not compared. |

An L0 implementation can't tell an undetermined mode from one that needs inversion, so it reports both as
`beyond_profile` ([`levels.md`](levels.md), L0).

### A case's outcome

| Outcome | Holds |
|----|----|
| `accepted` | `witness`: every determined variable's value, and no latent variable's value. `shapes`: every shape, evaluated. |
| `rejected` | `check`, `at` and `value`, below. |

A rejection reports a single failure:

| Key | Holds |
|----|----|
| `check` | `membership` (a variable's declared membership, or a dim's implicit one), `equality` (two values of one node disagree), `relation` (a `such_that` item is false), or `division_by_zero`. |
| `at` | The path of the constraint that failed: the variable's `for_some` entry, the dim, or the `such_that` item. |
| `value` | The value that failed it. It is absent for `relation`. |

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

## Not covered yet

- **Partly bound shapes**, where only some of a shape's dims are given, and symbolic given values
  ([#6](https://github.com/crutcher/bunsen-dimsolve/issues/6)).
- **Rank variables and ellipsis dims.**
- **Conformance metadata**: the profile a case needs, and where expected results are stored. These belong to the
  conformance corpus.
