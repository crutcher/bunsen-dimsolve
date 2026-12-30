# Conformance Case and Result Format

> **Status: draft.** This format is for exchange and conformance. It doesn't depend on any implementation's
> internal representation, and it is not the surface syntax of bunsen's contracts.

A **conformance case**, or **case**, is made of:

- a contract;
- the **instances** that give the contract's parameters their values;
- the **invocations**: each gives the values of the contract's accepted shapes, under one instance.

These are written forms of the caller's objects ([`stages.md`](stages.md), The caller's operations): the contract
is compiled into a `ProcessTemplate`, each instance gives a `ProcessInstance`, and each invocation is a
`ProcessInvocation` of one of them.

A **result** is what an implementation gives for a case under its profile, stage by stage
([`stages.md`](stages.md)). Both are YAML documents, expressions included: an expression is a YAML scalar or a
YAML list.

Every document is read by each language's YAML library, and an implementation writes no parser of its own. An
expression has no precedence rules, because every operation is a list that begins with its operator.

## Reading YAML

Case and result documents follow the YAML rules of fdl's conformance corpus:

- the YAML 1.2 core schema, and only the core tags;
- a key written twice is refused;
- an integer is within ±(2⁵³ − 1), and a YAML integer beyond it breaks this rule, as a key written twice does;
- anchors and aliases are allowed.

A key that this page doesn't describe is refused.

A YAML 1.1 reader gets some of these wrong. Read with a YAML 1.2 reader, or one configured to these rules.

## Numbers

Values are exact rationals ([#2](https://github.com/zspacelabs/caliper-contracts/issues/2)). A number is written as a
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

**Values are bounded.** A value is **bounded** when, reduced, its numerator and its denominator are each at most
2⁵³ − 1 (9007199254740991) in magnitude: the YAML integer limit, and JavaScript's limit for exact integers. Every
number written in a case is bounded, and so is every value a node takes ([`stages.md`](stages.md), Values past the
bound). A value that isn't is **past the bound**.

- A number atom written past the bound is `bound`, at read. It is checked once reduced, so `18014398509481982/2` is
  bounded, and `1/9007199254740992` is not. A YAML integer past it breaks a rule of reading YAML: `yaml`.
- A computed value past the bound is a `bound` failure at its node, at the stage that computes it: a problem at
  resolve, a refusal at instantiate, or a rejection at invoke.
- The bound's **exponent limit** is the largest `n` with 2ⁿ bounded: 52. A rational other than 0, 1 and −1 has,
  reduced, a numerator or a denominator of magnitude at least 2, so its power with an exponent past the limit in
  magnitude is past the bound. [`levels.md`](levels.md) uses it for powers in coefficients (L5, Coefficients), and
  it moves with the bound.

In a YAML position that takes a number, write either:

- a YAML integer, `10`, or
- a YAML string holding a number atom, `3/2` or `"-129/32"`.

A YAML float (`1.5`) is refused. YAML 1.2 reads an unquoted `3/2` as a string, so it needs no quotes. A whole number
within the bound is a YAML integer, so it never needs quotes either.

## Expressions

### Syntax

```
expr       := atom | '[' operator (',' expr)+ ']'
atom       := number | name
name       := [a-z] [a-z0-9]* ('_' [a-z0-9]+)*
relation   := '[' relational ',' expr ',' expr ']'
operator   := '$' word      -- one of Operators, below: $add, $mul, …
relational := '$' word      -- one of Relations, below: $eq, $lt, …
```

**An expression is YAML.**

- An **atom** is a YAML scalar: a number, as a YAML integer or a number atom in a YAML string (`3/2`), or a name.
- A **term** is a YAML list. Its first item is its operator or its relation, and every other item is an
  expression: `[$add, [$mul, h_win, tile], 2]`.
- An operator or a relation is `$` and a word, and no name holds `$`, so the two never share a spelling. Every
  operator is a plain YAML scalar and a plain path step, and its word is free as a name: `max` is a name, and
  `$max` the operator.
- No item needs quotes: a name, a number atom and an operator never hold a character that YAML reads specially.

**Writing an expression.** The tree and results write an expression in one form: each term as a flow list, with
its items separated by `, `, and each number reduced, written as a result writes numbers
([Writing YAML](#results)): `[$lt, [$mul, 2, pad], "3/2"]`. An expression is compared as a YAML value, as the rest
of a result is ([Comparing results](#comparing-results)).

**Names are safe in every target.** A name is chosen from the names that every target takes as written, with the
pitfalls left out, so that it is the same identifier everywhere and never needs escaping or quoting. The targets
are Python, where a name may become an identifier, and YAML, where it is a key or a plain string. One pattern and
one reserved list serve every target, whatever the target of a given use.

The `name` grammar is lowercase snake_case: a lowercase letter, then lowercase letters and digits, in runs joined
by single underscores. So:

- no capital letter, so that no two names differ only in letter case, and a name never reads as a Python constant
  or a YAML bool written with a capital (`True`, `On`);
- no leading or trailing underscore, which Python reads as private or unused, and no double underscore, which it
  mangles;
- no `$`, which marks what is not a written name: an operator or a relation (`$add`), an implicit sym that
  purification introduces (`$n`), and a path's root outside the contract (`$case`).

A string that breaks the grammar is not a name: it is `syntax`, in an expression or in a name position.

**Reserved names.** A name may not be:

- a Python keyword, hard or soft, that the grammar allows: `and`, `as`, `assert`, `async`, `await`, `break`,
  `case`, `class`, `continue`, `def`, `del`, `elif`, `else`, `except`, `finally`, `for`, `from`, `global`, `if`,
  `import`, `in`, `is`, `lambda`, `match`, `nonlocal`, `not`, `or`, `pass`, `raise`, `return`, `try`, `type`,
  `while`, `with`, `yield`;
- a word that a YAML reader may read as something other than a string: `true`, `false` and `null`, which YAML
  1.2 reads so, and `yes`, `no`, `on` and `off`, which YAML 1.1 readers do. YAML 1.1 also lists `y` and `n`, but
  they are left free, because `n` is a common dim name, and the YAML 1.1 readers in use, Python's among them,
  read both as strings.

The list is closed: it changes only with this page. A reserved word is `reserved_name`.

### Operators

Each operator's meaning, and the conditions under which it can be inverted, are set by
[#3](https://github.com/zspacelabs/caliper-contracts/issues/3). The level that introduces each one, the level from
which the determination may invert, open or split it, is set by [`levels.md`](levels.md). The format fixes only
their spelling and their arity:

| Operator | Arity | Meaning | Level |
|----|----|----|----|
| `$add` | ≥ 2 | Sum of all its arguments | L0 |
| `$mul` | ≥ 2 | Product of all its arguments | L0 |
| `$sub` | 2 | Difference | L0 |
| `$neg` | 1 | Negation | L0 |
| `$ratio` | 2 | Exact division | L0 |
| `$div`, `$mod` | 2 | Floored quotient and remainder, by a positive divisor | L3 |
| `$floor`, `$ceil` | 1 | Rounding to an integer | L3 |
| `$min`, `$max` | ≥ 2 | Least and greatest of its arguments | L4 |
| `$abs` | 1 | Absolute value | L4 |
| `$if` | 1 to 3 | `[$if, relation, then, else]`, or a short form, below | L4 |
| `$pow` | 2 | Power | L5 |

`$add` and `$mul` are the group sum and the group product. `[$add, a, b, c]` is one node with three arguments, not a chain of
binary nodes. There is no empty or one-argument form. Its value is taken from the left: `[$add, a, b, c]` is `(a + b) + c`,
and its **partial results**, here `a + b`, are values of the node, bounded as its result is
([`stages.md`](stages.md), Values past the bound).

**Short forms of `$if`.** An `$if` may leave out its branches: `[$if, p, e]` is `[$if, p, e, 0]`, and `[$if, p]` is
`[$if, p, 1, 0]`. A missing else branch is 0, and a missing then branch is 1, so `[$if, p]` is 1 when `p` holds and 0
otherwise, and `[$if, p, e]` is `e` when `p` holds and 0 otherwise, without `e` being evaluated. Resolve writes the
short forms out, so no later stage sees one, and a result prints the long form.

**Operand memberships.** Some operators take only some values of an operand, as a dim position takes only
`int_ge_1`. Each puts a membership (below) on that operand:

| Operator | Operand | Membership | When |
|----|----|----|----|
| `$ratio` | the divisor | `rat_ne_0` | always |
| `$div`, `$mod` | the divisor | `rat_gt_0` | always |
| `$pow` | the exponent | `int` | always |
| `$pow` | the base | `rat_ne_0` | when the exponent is negative |

An operator has no value when an operand is outside its membership. Each such operand gives a **requirement**,
checked at the stage that first has its value, and only where forward evaluation reaches it: a requirement in an
`$if` branch is guarded by the `$if`'s condition ([`stages.md`](stages.md), resolve).

**Relations** compare two expressions. They are not values, so they may appear only as a rule (`rules`), as a
declared requirement's guard (`requires`), or as the first argument of `$if`:

| Relation | Level |
|----|----|
| `$eq` | L0 |
| `$lt`, `$le`, `$gt`, `$ge`, `$ne` | L4 |

Every implementation reads, resolves and evaluates every operator and relation, whatever its level. A contract
is *beyond profile* at a level below one it writes only when its determination is stuck on a term that applies it
([`levels.md`](levels.md), What a level cuts). It is never an invalid case.

## Cases

The running example of [#1](https://github.com/zspacelabs/caliper-contracts/issues/1), with `tile` as a parameter,
under two instances:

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
    a: [b, [$add, [$mul, h_win, tile], 2], [$add, [$mul, w_win, tile], 2], c]
  yields:
    b: [b, h_win, w_win, [$mul, c, 8]]
instances:
  tile_32: {tile: 32}
  tile_0:  {tile: 0}
invocations:
  tiles_evenly:     {instance: tile_32, shapes: {a: [10, 130, 66, 3]}}
  height_not_tiled: {instance: tile_32, shapes: {a: [10, 131, 66, 3]}}
  no_tile:          {instance: tile_0,  shapes: {a: [10, 130, 66, 3]}}
```

A contract with no parameters has no `instances`, and its invocations have no `instance`. Writing `let: {tile: 32}` in
place of the parameter gives the same solves, with `tile` fixed in the contract.

### `contract`

| Key | Holds |
|----|----|
| `name` | Optional. The contract's name: a `name` (Expressions, Syntax). It is in no namespace, and no expression refers to it. |
| `label` | Optional. A one-line title: a string of at most 80 characters. Since it holds no control character, it holds no line feed or carriage return. |
| `description` | Optional. Text over any number of lines, in Markdown ([CommonMark](https://spec.commonmark.org/)), for a reader: the docs build renders it. A runner compares it as a string, and never reads its Markdown. |
| `params` | Optional. A map from each parameter's name to its membership. A parameter is bound by instantiation, never by a call. |
| `for_some` | A map from each variable's name to its membership. Required. A variable is never given: the solve determines it from the parameters and the accepted shapes ([`stages.md`](stages.md), rule 3). A variable is **public** or **internal** (the membership's `witness`, below): only a public variable's value is given back to the caller. |
| `let` | Optional. An ordered map from a sym's name to its definition, below. Each definition's expression uses only parameters, variables and earlier syms. |
| `rules` | Optional. A map from a rule's name to a relation that must hold, below. |
| `requires` | Optional. A map from a declared requirement's name to a membership that a term must be in, under guards, below. |
| `accepts`, `yields` | Maps from a shape's name to its list of dim expressions. At least one shape is required, across both; with none, the problem is `missing_key`, at `accepts`. |

**Text.** A character is a Unicode code point. `label` and `description` hold no control character (U+0000 to
U+001F, and U+007F to U+009F), apart from the line feed in a `description`. A text is the string as read, once YAML's escapes are undone. The three keys describe the contract
and have no meaning for a solve: read checks them and keeps them in the tree, and resolve leaves them out of the
system.

**Namespaces.**

- Parameters, variables and syms share one namespace, which expressions refer to.
- Shape names form a second namespace, never referred to by an expression. A shape and a variable may share a
  name, as `b` does in the example.
- A shape name is used once, across `accepts` and `yields`.

**Dims.** Each dim is an expression. A dim position is implicitly a member of ℤ ∩ [1, ∞) (`int_ge_1`), whatever
its expression.

**Definitions.** A `let` entry names an internal node of the system. It is written in one of two ways:

- as its expression alone: `tile2: [$mul, tile, 2]`;
- as a map with `be`, its expression, together with the keys of a membership (below), which constrain the sym's
  value to a class and a range: `window: {be: [$mul, h_win, w_win], domain: int, le: 4096}`. Its `domain` is required,
  as in every membership: a sym with no membership is written as its expression alone, and `{be: [$mul, a, b]}` is
  `missing_key`, at its `domain`.

A sym's membership must hold, like a variable's. Where a variable's membership is a check on a value the schedule
assigns, a sym's membership is a check on a value the schedule evaluates. Both are checked at the earliest stage
that has the value ([`stages.md`](stages.md), rule 1). The solver may also use a sym's membership as it uses a
variable's: as an integrality or congruence condition on the nodes the sym is defined from.

**Rules.** A rule is a named relation between two expressions, which must hold:

```yaml
rules:
  square_windows: [$eq, h_win, w_win]
  fits_cache:     [$le, [$mul, h_win, w_win, c], 65536]
```

- An **equality rule** is an equation of the system, like a dim's or a definition's. The schedule may use it to
  determine an unknown, if determine matches it to one. Otherwise, it is a check.
- A **comparison rule** (`$ne`, `$lt`, `$le`, `$gt`, `$ge`) is a check, never an equation: no value is solved from it.
  Whether a level may use an ordering rule (`$lt`, `$le`, `$gt`, `$ge`) to bound a solve is
  [`levels.md`](levels.md)'s.
- A rule is checked at the earliest stage that has the values it reads. A rule over constants alone is checked at
  resolve: one that doesn't hold is `never_holds`. A rule over parameters alone that reads a parameter is checked
  when the process template is instantiated, and is part of its signature ([`stages.md`](stages.md)).

**Requires.** A **declared requirement** says that a term's value is in a membership wherever its guards hold. It is
written in the form a result publishes an implied rule in, so that an author can **promote** a requirement that
resolve discovered into the contract, as an inferred type is written down:

```yaml
requires:
  d_ok: {term: [$sub, t, k], domain: rat, ne: 0, when: [[$gt, t, 0]]}
```

| Key | Holds |
|----|----|
| `term` | Required. An expression: the value that must be in the membership. |
| `when` | Optional. A list of relations, its guards. With none, it always applies. |
| `domain`, `ge`, `gt`, `le`, `lt`, `ne`, `mod`, `rem` | The membership, as below. `witness` is not allowed. |

- **Guards.** The guards are evaluated in order, each only where those before it hold, and the term only where all
  of them hold. So the operators' requirements inside a guard or the term are guarded too
  ([`stages.md`](stages.md), resolve).
- **When it is checked.** Like a rule, at the earliest stage that has the values its term and its guards read. One
  over constants alone is checked at resolve: where its guards hold and its term is outside its membership, it is
  `never_holds`. One over parameters alone that reads a parameter is part of the signature.
- **Promoting.** An implied rule `{at, membership, when}` becomes a declared requirement with `term`, the term at
  `at`, written as an expression; the membership's keys; and the same `when`. The declared requirement then covers the implied rule,
  so pruning leaves the implied rule out ([`stages.md`](stages.md), prune). The values accepted are the
  same.

**Membership.** A membership is a map:

| Key | Holds |
|----|----|
| `domain` | `int`, `rat`, or a named class (below). Required. |
| `ge`, `gt` | Optional, at most one of the two: a lower bound, inclusive or exclusive. A number. |
| `le`, `lt` | Optional, at most one of the two: an upper bound, inclusive or exclusive. A number. |
| `ne` | Optional: the values excluded from the membership. A number, or a list of at least two numbers in strictly increasing order. A membership that a result or a stage file writes gives one excluded value as a number, and several as a list. |
| `mod`, `rem` | Optional, only with `domain: int`: a residue class. The value is `rem` modulo `mod`. `mod` is an integer ≥ 1, and `rem` is an integer with 0 ≤ `rem` < `mod`, default 0. Together with the bounds, it gives a stride-interval ([#6](https://github.com/zspacelabs/caliper-contracts/issues/6)). |
| `witness` | Optional, `for_some` only: `public` or `internal`. The default is `public` for a variable named anywhere in a dim of `accepts` or `yields`, and `internal` for any other. A public variable's value is in every accepted invocation's witness; an internal variable's never is, below. |

A membership holds a class (its `domain`, and its residue class if it has one) and a range in that class (its
bounds). Parameters, variables and syms all take one. For example, `{domain: int, ge: 1, mod: 32, rem: 2}` is
{2 + 32k : k ∈ ℤ} ∩ [1, ∞), so it is {2, 34, 66, …}.

**Named classes.** A `domain` may name a class, which is short for a domain and the keys beside it:

| Name | Short for | The set |
|----|----|----|
| `int_ge_1` | `{domain: int, ge: 1}` | ℤ ∩ [1, ∞): the implicit membership of dims |
| `int_ge_0` | `{domain: int, ge: 0}` | ℤ ∩ [0, ∞) |
| `int_ne_0` | `{domain: int, ne: 0}` | ℤ ∖ {0} |
| `rat_gt_0` | `{domain: rat, gt: 0}` | ℚ ∩ (0, ∞) |
| `rat_ge_0` | `{domain: rat, ge: 0}` | ℚ ∩ [0, ∞) |
| `rat_ne_0` | `{domain: rat, ne: 0}` | ℚ ∖ {0} |

- **The names spell their meaning:** `<domain>_<key>_<value>`, with the membership's own keys. Words whose meaning
  depends on a convention, such as "positive" or "natural", are not used.
- **Expansion.** Resolve replaces a named class by what it is short for, and keeps the other keys written beside
  it: `{domain: int_ge_1, le: 64}` is `{domain: int, ge: 1, le: 64}`. No later stage sees a name. A key the class
  already sets, or that key's pair (`ge` and `gt`, `le` and `lt`), may not be written beside it.
- **Printing.** A result always writes a membership expanded, with `rem` left out when it is 0, since that is its
  default. An implementation may print one with a name for a
  reader, in messages or docs: it takes the first class in the table whose keys and values the membership holds,
  and writes the rest beside it. Expanding what it prints gives back the same membership.

### `instances`

A map from an instance's name to its parameter values: `{name: number}`, giving every parameter, and nothing
else. It is present exactly when the contract has `params`, the key, even as `params: {}`; otherwise the problem
is `given_mismatch`, at `$case.instances`.

An instance's values are its caller's, so a problem in them is the instance's, not the case's. A problem at a path
inside `$case.instances.<name>`, such as a missing or unknown parameter (`given_mismatch`), a value that isn't a
number (`not_a_number`) or a number past the bound (`bound`), makes that instance's outcome `invalid`, with the
problem in its report. The case stays valid, and its other instances run. Every other problem, one in the
contract among them, is the case's: so is a problem with an instance's key, such as a key that isn't a name, since
it names no instance. An instance's problems are at its own path, or at one key below it.

Resolve checks an instance's parameter names only when read found no problem in its values, as it runs on a case
only when read found none in the case. So an instance with read's problems has those alone.

### `invocations`

A contract is solved in one direction only: from its parameters and the values of its accepted shapes to its
yields ([`stages.md`](stages.md), rule 3). An invocation gives those values. `invocations` is a map from an
invocation's id, a name, to `{instance?: name, shapes?: {name: [numbers]}}`. It is optional: a case with none
asks only the
static questions, whether the contract is valid and solvable within the profile, and whether its instances can be
instantiated.

**Given values.**

- An invocation gives every shape of `accepts`, and nothing else: no shape of `yields`, and no variable. Those are what
  the solve gives. With no accepted shapes, `shapes` may be left out.
- A shape is given with as many dims as the contract declares for it.
- An invocation names its `instance` exactly when the case has `instances`.

### Paths

Results, stage files and diagnostics point into a case by **path**. Paths are **contract-relative**: everything in
a contract is local to it, so a path into the contract starts at one of its sections, with no root. A document that
holds a contract, such as a case, finds the contract first and then follows the path.

- **Contract path.** A section's key, then keys joined by `.`, and list items as `[i]`: `accepts.a[1]`,
  `for_some.h_win`, `let.tile2.be`, `requires.pos.when[0]`. A missing key's path is the path it would have, as
  `accepts` for a contract with no shapes.
- **Term path.** A path to a sub-expression adds a **step**, `.op[i]`, for each list it steps into: `op` is the
  list's operator or relation, and `i` is the index of an argument, counted from 0, with the operator not
  counted, so that `i` is the YAML item's index less one. In `accepts.a[1]`, which holds `[$add, [$mul, h_win, tile], 2]`:
  - `accepts.a[1].$add[0]` is `[$mul, h_win, tile]`;
  - `accepts.a[1].$add[0].$mul[1]` is `tile`.

  So each step names the operator it steps through: in `[$if, [$gt, h, 3], [$div, h, t], 1]`, `t` is at `.$if[1].$div[1]`, and
  `h` in the condition at `.$if[0].$gt[0]`. An `$if` in a short form counts the arguments written. A list whose
  first item is not an operator or a relation has no term paths inside it. A step's operator starts with `$`, which no key holds, so a step never reads as a key;
  and a step follows a `.`, so it never reads as a path's root, below.
- **A caller's values.** A path outside the contract starts with `$`:
  - `$values.<name>` is a parameter's value, in the instance whose result reports it, as fdl writes a caller's
    values;
  - `$accept.<shape>[i]` is the value given for an accepted dim;
  - `$yield.<shape>[i]` is the value a yielded dim takes in a solution. No document writes one yet.
- **The case.** `$case` is the case document as a whole, and `$case.<keys>` a path into it outside the contract,
  as `$case.instances.short` or `$case.invocations.lost.instance`. `$case.contract` is the contract as a whole, as
  where it is not a map.

### Reading a case

Every place in a case is one of these **positions**, and what it may hold is fixed:

| Position | Where | Holds | Otherwise |
|----|----|----|----|
| **expression** | a dim; a `let` entry's expression or its `be`; a rule; a declared requirement's `term`, and each item of its `when` | an atom, or a term: a YAML list (Expressions, Syntax) | a bool or a null: `reserved_name`; a float: `syntax`; a map: `wrong_kind`; within a list, at each item, as below |
| **number** | a membership's bounds, `ne` or each item of its list, `mod` and `rem`; an instance's values; an invocation's given values | a YAML integer, or a number atom in a YAML string | `not_a_number`, and for `ne`, anything but a number or a YAML list; a number atom past the bound: `bound` |
| **name** | a contract's `name`; the keys of `params`, `for_some`, `let`, `rules`, `requires`, `accepts`, `yields`, `instances`, `invocations`, and of given values; an invocation's `instance` | a YAML string that is a `name` (Expressions, Syntax) | a reserved word, or a bool or a null: `reserved_name`; anything else: `syntax` |
| **text** | a contract's `label` and `description` | a YAML string: a scalar that the core schema reads as a string, so `"3"` but not `3`; by the rules of Text, above | a number, a bool, a null, a list or a map: `wrong_kind`; a string that breaks those rules: `text_form` |
| **word** | `domain`; `witness` | for `domain`, a YAML string: `int`, `rat` or a named class; for `witness`, a YAML string: `public` or `internal` | the wrong YAML kind: `wrong_kind`; another word: `membership_form` |
| **map** or **list** | everything else | the keys and items this page gives it | the wrong YAML kind: `wrong_kind`; a key this page doesn't give: `unknown_key`; a required key absent: `missing_key`, at the absent key's path |

Every name, not only the names that expressions refer to, follows the `name` grammar and the reserved-word rule
(Names are safe in every target).

**In an expression:**

- Each argument of a term is an expression position of its own, at its term path: a bool or a null is
  `reserved_name`, a float is `syntax`, and a map is `wrong_kind`.
- A string that is neither a number atom nor a name is `syntax`, at its term path: `"($add a b)"`, an operator
  where a value goes, and `$x` among them.
- A number atom past the bound is `bound`, at its term path.
- A list that is empty, or whose first item is not an operator or a relation, is `syntax`, at the list's term path,
  and nothing inside the list is checked.
- An operator or a relation with the wrong number of arguments is `arity`, at the list's term path.
- A reserved word as an argument is `reserved_name`, at its term path.
- Every term of an expression is checked, the arguments of a term with a problem of its own among them:
  `[$neg, a, off]` is `arity` at the list and `reserved_name` at `.$neg[1]`. `[foo, $x]` and `[]` are `syntax`
  at their own term paths, with nothing checked inside.

**Which problems are reported.**

- Read reports `yaml`, `wrong_kind`, `unknown_key`, `missing_key`, `syntax`, `not_a_number`, `reserved_name`,
  `text_form` and `arity`, and `bound` for a written number. Resolve reports the other codes, and `bound` for a constant's value.
- A problem is reported by the first stage that has any: when read reports problems, resolve does not run.
- Read checks every position. It looks no further into a position that has a problem: there is no `unknown_key`
  inside a list given in place of a map, and nothing is checked inside a list headed by no operator. Within an
  expression, every term is checked (In an expression, above).
- `yaml` is reported alone, at `$case`. A YAML key written twice is `yaml`.
- Problems are ordered by `at`, compared as text by code point, and then by `code`. The same problem is reported
  once.

### Resolving a case

Resolve runs on a case that read has no problem with, and checks all of the following. Each problem is reported
at the path given. The **expression namespace** is the names of `params`, `for_some` and `let`, taken in that
order; the **shape namespace** is the names of `accepts` and then `yields`.

| Code | Reported for | At |
|----|----|----|
| `duplicate_name` | a name already defined earlier in its namespace, in the order above | the later entry |
| `unknown_name` | a name in an expression that the expression namespace doesn't define | its term path |
| | an invocation's given shape that is not a shape | the given shape |
| | an invocation's `instance` that is not an instance | the invocation's `instance` |
| `let_order` | a name in a `let` expression that is its own sym or a later one | its term path |
| `relation_position` | a rule whose expression is not a relation | the rule |
| | an item of a declared requirement's `when` that is not a relation | the item |
| | a relation that is neither a rule's whole expression, an item of `when`, nor the first argument of an `$if` | its term path |
| | an `$if` whose first argument is not a relation | the argument's term path |
| `membership_form` | a `domain` other than `int`, `rat` or a named class | the `domain` key |
| | a key that the named class in `domain` sets, or that key's pair | the key |
| | `gt` with `ge`; `lt` with `le` | the `gt` or `lt` key |
| | `mod` or `rem` with `domain: rat`; `mod` other than an integer ≥ 1; `rem` without `mod`, or other than an integer in [0, `mod`), where `mod` is an integer ≥ 1, or other than an integer, where it isn't | the `mod` or `rem` key |
| | `witness` outside `for_some`, or a word other than `public` or `internal` | the `witness` key |
| `given_mismatch` | `instances` without `params`, or `params` without `instances` | `$case.instances` |
| | an instance that lacks a parameter | the instance |
| | an instance's value for a name that is not a parameter | the value |
| | an invocation that names an `instance` when the case has no instances | the invocation's `instance` |
| | an invocation that names no `instance` when the case has instances; an invocation that doesn't give a shape of `accepts` | the invocation |
| | an invocation's given shape that is a shape of `yields`; a given shape with a number of dims other than its declaration's | the given shape |
| `operand_domain` | a requirement whose operand and guards are all constant, whose guards hold, and whose operand is outside its membership ([`stages.md`](stages.md), resolve) | the operand's term path |
| `never_holds` | a rule over constants alone that doesn't hold; a declared requirement over constants alone whose guards hold and whose term is outside its membership | the rule, or the declared requirement |
| `bound` | a constant term whose value is past the bound, where its guards hold ([Numbers](#numbers)) | its term path |

- A name that is defined twice refers to its first definition.
- A **constant** is a number, an expression of constants alone, or a sym whose definition is a constant. A
  constant operand outside its membership is reported only where its guards hold, whatever the other operands:
  `[$if, [$lt, 1, 0], [$ratio, 1, 0], 2]` has no problem, and `[$ratio, c, 0]` has one, whatever `c` is.
- A membership whose `domain` is not `int`, `rat` or a named class is not checked for the rules that depend on its domain: those
  of `mod` and `rem`.

## Results

A result follows the stages ([`stages.md`](stages.md)):

| Part | Stage |
|----|----|
| `outcome`, `problems` | read and resolve |
| `signature` | resolve |
| `determination` | determine |
| `template` | determine, and prune's marks |
| `instances` | instantiate |
| `invocations` | invoke |

The result of the case above, under `L1`:

```yaml
profile: {level: L1, extensions: []}
outcome: valid
signature:
  params: {tile: {domain: int, ge: 1}}
  rules: []
  requires: []
determination:
  outcome: solvable
  cases:
    - bindings:
        - {unknown: b, at: "accepts.a[0]", round: 0}
        - {unknown: c, at: "accepts.a[3]", round: 0}
        - {unknown: h_win, at: "accepts.a[1]", round: 1}
        - {unknown: w_win, at: "accepts.a[2]", round: 1}
      checks: []
template:
  implied: []
  determinacy:
    - {at: "accepts.a[1].$add[0].$mul[1]", membership: {domain: rat, ne: 0}, pruned: true}
    - {at: "accepts.a[2].$add[0].$mul[1]", membership: {domain: rat, ne: 0}, pruned: true}
  call:
    - {at: "yields.b[0]", membership: {domain: int, ge: 1}, pruned: true}
    - {at: "yields.b[1]", membership: {domain: int, ge: 1}, pruned: true}
    - {at: "yields.b[2]", membership: {domain: int, ge: 1}, pruned: true}
    - {at: "yields.b[3]", membership: {domain: int, ge: 1}}
instances:
  tile_32: {outcome: instantiated}
  tile_0:
    outcome: refused
    check: membership
    at: $values.tile
    value: 0
invocations:
  tiles_evenly:
    outcome: accepted
    witness: {b: 10, h_win: 4, w_win: 2, c: 3}
    shapes: {a: [10, 130, 66, 3], b: [10, 4, 2, 24]}
  height_not_tiled:
    outcome: rejected
    failures:
      - {check: membership, at: for_some.h_win, value: 129/32}
  no_tile:
    outcome: not_run
```

**Notes on this result.**

- `tile_0` is refused once, when it is instantiated, against `tile`'s membership. Its invocation is not run.
- Solving `h_win` from `a₁` inverts `[$mul, h_win, tile]`, which is one-to-one only when `tile ≠ 0`, and so does
  solving `w_win` from `a₂`. `tile`'s membership already implies that, so pruning marks both conditions. With
  `tile: {domain: int}`, nothing covers the first, and the first covers the second. Under `tile_0` the first fails,
  and the instance is `undetermined`, with `free: [h_win, w_win]`. The value `0` breaks no rule of the parameter domain, but with it
  the accepted shape doesn't determine `h_win`.
- Each yielded dim must be an integer ≥ 1, at the call. For `b`, `h_win` and `w_win`, each variable's own membership
  covers that, so pruning marks them; nothing covers `[$mul, c, 8]`.
- Under `L0`, the determination is `beyond_profile`: solving `h_win` from `a₁` is an inversion.

**Writing YAML.** A result is a YAML document, read as a case is ([Reading YAML](#reading-yaml)). A string that
YAML would read as something else is quoted: a path that holds `[` or `]` inside a flow collection, as in
`{at: "accepts.x[1]"}`, and a word such as `true` or `null`. A number is written plain when it is an
integer, and otherwise as a quoted number atom, such as `"129/32"`; either way, it is compared by its value.

### The document

| Key | Holds |
|----|----|
| `profile` | `{level, extensions}`: the profile the result was made under. |
| `outcome` | `valid`, or `invalid`: the case breaks a rule of this page. |
| `problems` | Present only when `invalid`. Each problem is `{at, code}`, ordered by `at` and then by `code`. |
| `signature` | Present only when `valid`. The parameters' domain as written: `params`, each parameter's membership as declared; `rules`, the names of the written rules over parameters alone that read a parameter, sorted; `requires`, the names of the declared requirements over parameters alone that read a parameter, sorted. |
| `determination` | Present only when `valid`. The determination's outcome. |
| `template` | Present only when `valid`. The complete template ([`stages.md`](stages.md), The complete template): `implied`, every implied rule; `determinacy`, every determinacy condition, present only when the determination is `solvable`; and `call`, every call requirement; with `latent`, each existence condition is among the implied rules or the call requirements ([`levels.md`](levels.md), `latent`). Each is a requirement, below, or a block condition, ordered by `at`. Each item that pruning leaves out is marked ([`stages.md`](stages.md), prune). |
| `instances` | Present only when `valid` and the case has instances. One instance outcome for each instance, an `invalid` one among them. |
| `invocations` | Present only when `valid`, the determination is `solvable`, and the case has at least one invocation: a case with `invocations: {}` has none. One invocation outcome for each invocation. |

A **requirement**, an implied rule or a determinacy condition, is a map:

| Key | Holds |
|----|----|
| `at` | The operand's term path; for a position's requirement, the sym's `let` entry or the yielded dim ([`stages.md`](stages.md), resolve). |
| `membership` | The membership its value must be in, written expanded. |
| `when` | Present only when it has guards: its guards, each a relation, written as an expression, outermost first. A determinacy condition's are its case's, in split order ([`levels.md`](levels.md), L4). |
| `pruned` | Present, and `true`, only when the cover rule leaves it out ([`stages.md`](stages.md), prune). |

For example, `[$if, [$lt, k, 0], [$ratio, 1, t], [$pow, t, k]]`, written at `yields.y[0]`, with `t` and `k` parameters of
`domain: rat`, gives three requirements:

- `rat_ne_0` at `.$if[1].$ratio[1]`, the divisor `t`, under `[$lt, k, 0]`;
- `rat_ne_0` at `.$if[2].$pow[0]`, the base `t`, under `[$ge, k, 0]` and `[$lt, k, 0]`;
- `int` at `.$if[2].$pow[1]`, the exponent `k`, under `[$ge, k, 0]`.

The first covers the second ([`stages.md`](stages.md), prune), so pruning marks the second:

```yaml
implied:
  - {at: "yields.y[0].$if[1].$ratio[1]", membership: {domain: rat, ne: 0}, when: [[$lt, k, 0]]}
  - {at: "yields.y[0].$if[2].$pow[0]", membership: {domain: rat, ne: 0}, when: [[$ge, k, 0], [$lt, k, 0]], pruned: true}
  - {at: "yields.y[0].$if[2].$pow[1]", membership: {domain: int}, when: [[$ge, k, 0]]}
```

The second can never apply, since its guards can't both hold, but guards are not solved: it is left out only
because the first covers it.

`determinacy` lists every determinacy condition ([`stages.md`](stages.md), determine), with those pruning leaves out marked, ordered by
`at`, or a block by its first equation's path, and then in case order ([`levels.md`](levels.md), L4). Each is a
requirement, or a **block condition** ([`levels.md`](levels.md), L2), which is a map:

| Key | Holds |
|----|----|
| `block` | The paths of the block's equations, in path order. |
| `variables` | The variables it binds, sorted. |
| `when` | Present only when it has guards: its case's, as a requirement's. |

For example, with `accepts: {a: [[$add, h, [$mul, k, w]], [$sub, h, w]]}` and a parameter `k`, the block binds `h` and `w`, and is
singular when `k` is `-1`:

```yaml
determinacy:
  - {block: ["accepts.a[0]", "accepts.a[1]"], variables: [h, w]}
```

Pruning leaves out no block condition.

**Problem codes:**

| Code | Meaning |
|----|----|
| `yaml` | The document can't be read as YAML. |
| `wrong_kind` | A YAML node of the wrong kind: a list, a map or a scalar where another is needed. |
| `unknown_key` | A key that this page doesn't describe. |
| `missing_key` | A required key is absent. |
| `syntax` | In an expression, a string that is neither a number atom nor a name, a float, or a list that is empty or headed by no operator or relation; or a name position that does not hold a name. |
| `not_a_number` | A number position holds something else. |
| `reserved_name` | A name that may not be used. |
| `text_form` | A contract's `label` longer than 80 characters, or a `label` or `description` with a control character other than, in a `description`, the line feed. A key that breaks both rules has one problem. |
| `unknown_name` | A name that is never defined, including an invocation's unknown `instance` or given shape. |
| `duplicate_name` | A name defined more than once in its namespace. |
| `arity` | An operator with the wrong number of arguments. |
| `relation_position` | A relation where a value is needed, or a value where a relation is needed. |
| `let_order` | A `let` expression that uses a later sym, or itself. |
| `membership_form` | A membership that breaks its own rules: a `domain` other than `int`, `rat` or a named class; a key that its named class sets, or that key's pair; both `ge` and `gt`, or both `le` and `lt`; `mod` without `domain: int`; `mod` other than an integer ≥ 1; `rem` other than an integer in [0, `mod`); `ne` a list of fewer than two numbers, or not in strictly increasing order; `witness` outside `for_some`, or other than `public` or `internal`. |
| `given_mismatch` | Given values that don't match what they give: `instances` without `params`, or `params` without `instances`; an instance that doesn't give exactly the parameters, which is that instance's problem; an invocation that doesn't give exactly the accepted shapes, or that names an `instance` when there are none, or names none when there are some; a shape given with the wrong number of dims. |
| `operand_domain` | A constant operand outside the membership its operator puts on it, where its guards hold; or a constant sym or yielded dim outside its own membership ([`stages.md`](stages.md), resolve). |
| `never_holds` | A written rule or a declared requirement over constants alone that doesn't hold ([`stages.md`](stages.md), rule 1). |
| `bound` | A number past the bound: one written in a case, at read, or a constant's value, at resolve ([Numbers](#numbers)). |

### The determination's outcome

| Outcome | Holds |
|----|----|
| `solvable` | `cases`: the reference determination ([`levels.md`](levels.md)), one entry for each case, in case order, below. Its determinacy conditions are in `template`. |
| `undetermined` | `free`: the public variables that the parameters and the accepted shapes never determine, with the internal variables an observable reads unbound ([`levels.md`](levels.md), `latent`), sorted. |
| `beyond_profile` | `needs?` (`{level, extensions}`) and `at?` (a path). Both are for information only, and are not compared. |

An L0 implementation can't tell an undetermined contract from one that needs inversion, so it reports both as
`beyond_profile` ([`levels.md`](levels.md), L0).

**The reference determination.** Each entry of `cases` is a map. It names each unknown as a [system
file](#the-system) does: a variable by its name, and a quotient or a remainder as `{quotient: P}` or
`{remainder: P}`, with `P` its division's path.

| Key | Holds |
|----|----|
| `when` | Present only when the case has guards (L4): the case's guards, each a relation, written as an expression, in split order, as a determinacy condition's. A guard true of constants is not among them. |
| `bindings` | Each unknown that an equation binds alone, as `{unknown, at, round}`: the equation's path, and the round that binds it, round 0 being the direct reads. Ordered by round, then by `at`. |
| `blocks` | Present only when some are (L2): each block, as `{block, unknowns, round}`: its equations' paths in path order, and its unknowns, variables sorted by name, then quotients and remainders by path, a quotient before the remainder of its division. Ordered by round, then by first equation. |
| `sealed` | Present only with `latent` when some are: each sealed node, as `{node, at, round}`: the node as an operand, a sym's name or `{term: P}`; the path of the equation that sealed it; and the round. Ordered by round, then by `at`. |
| `checks` | The paths of the equations that define nothing, sorted. |

For example, `levels/l0/rounds` gives this. `half` and `same` read only `b` and `c`, so round 1 binds `n` and `w`; `wide`
reads `twice_n`, which reads `n`, so it is a check:

```yaml
determination:
  outcome: solvable
  cases:
    - bindings:
        - {unknown: b, at: "accepts.x[0]", round: 0}
        - {unknown: c, at: "accepts.x[1]", round: 0}
        - {unknown: n, at: rules.half, round: 1}
        - {unknown: w, at: rules.same, round: 1}
      checks: ["accepts.x[2]", rules.wide]
```

Its unknowns are those determine binds; an internal variable left unbound is in none of the lists. The `cases` are
compared only under `stages` ([Comparing results](#comparing-results)).

### An instance's outcome

Only `outcome` is compared strictly. What the other keys hold is the instance's report ([`stages.md`](stages.md),
Outcomes and reports).

| Outcome | Holds |
|----|----|
| `instantiated` | Nothing more. |
| `invalid` | `problems`: the instance's problems, each `{at, code}`, ordered by `at` and then by `code`, as a case's are. Its values break this page's rules. |
| `refused` | Legal values that the contract rules out. `check`, `at` and `value`. `check` is `membership`: a parameter's, at `$values.<name>`, a declared requirement's, at `requires.<name>`, with its term's value; or an implied rule's, at its `at`, with its operand's value; or `rule`, a written rule over parameters, at `rules.<name>`, with no `value`; or `bound`, a term past the bound that instantiate checks: one whose latest binding time, with its guards', is parameter ([`stages.md`](stages.md), Values past the bound), at its term path, with no `value`; or `vacuous`: no input can be accepted ([`stages.md`](stages.md), instantiate), with `at?`, for information only: at L1, the quotient whose value must be nonzero, and no `value`. |
| `unsolvable` | Legal values, consistent with the contract, for which the profile gives no solver. `free`, sorted: the public variables that the accepted shapes don't determine under these values. A determinacy condition fails, or a block that is structurally full rank is numerically singular. Only when the determination is `solvable`. The instance is unsolvable too when the variables it leaves free are all internal, and `free` is then empty. |

### An invocation's outcome

| Outcome | Holds |
|----|----|
| `accepted` | The process solution. `witness`: every public variable's value, keyed by its name, and nothing else: no internal variable appears in it, even by name. `shapes`: every shape, evaluated. |
| `rejected` | `failures`: the failures on the boundary ([`stages.md`](stages.md), invoke), each as below, ordered by `at`, then by `check`, then by `value`, with no value first. Never empty, except from an implementation that doesn't guarantee `diagnostics`: a fast strategy may give the rejection alone ([`stages.md`](stages.md), Outcomes and reports), and then `failures` is absent. With a `cases` failure, and only then, `forced`: a map from each forced variable to its value, and `inadmissible`: the inadmissible variables, sorted ([`levels.md`](levels.md), L4). Either may be empty. |
| `not_run` | Nothing more. The invocation's instance was not `instantiated`. |

A failure is a map:

| Key | Holds |
|----|----|
| `check` | `membership` (a variable's or a sym's declared membership, a dim's implicit one, a declared requirement's, or an operator's requirement's), `equality` (two values of one node disagree), `rule` (a rule or a guard is false), `determinacy` (a block is singular at the call: [`levels.md`](levels.md), L2; or more than one case holds, or one holds and another is undecided: L4), `cases` (no case holds, and no failure is shared by every taken case: L4), `inverse` (a power must take a value that no value of its operand gives it: [`levels.md`](levels.md), L5), or `bound` (a value past the bound: [Numbers](#numbers)). |
| `at` | The path of the constraint that failed: the variable's `for_some` entry, the sym's `let` entry, the dim, the declared requirement, the operator's requirement's operand, an inversion's requirement's operand or quotient ([`levels.md`](levels.md), L1), the rule, the first equation of a singular block, in path order, the term of a quotient or a remainder out of its range, or a defining equation ([`levels.md`](levels.md), L3), or a piecewise term: of a false guard, where two cases that hold part, or the case that holds and the first undecided one, or, for `cases`, the first split's where the taken cases' pieces differ (L4); or, for `inverse`, the power (L5); or, for `bound`, the node past it: a variable's `for_some` entry, a term's path, or, for a quotient or a remainder, its division's path. |
| `value` | The value that failed it. For `membership`, the value checked. For `equality` at an accepted dim, the value its expression evaluates to, which the given value differs from; at an equality rule, the value of its right side; at a defining equation, the value of its dividend. For `inverse`, the value the power had to take. It is absent for `rule`, `determinacy`, `cases` and `bound`. |

A failure that reads a value tainted by another failure is not reported. `at` is compared as text by code point,
as for problems. Which equation defines each variable is the level's reference determination
([`levels.md`](levels.md)).

## The corpus

The conformance corpus keeps each case in a folder of its own, laid out for a reader: the contract, then what each
stage makes of it, then the tests, a file each. A loader assembles the case document and its results from the files,
and what those mean is the rest of this page's. Each file is YAML read by this page's rules
([Reading YAML](#reading-yaml)).

### Groups

The corpus is a tree of **groups** and **cases**. A folder that holds a `contract.yaml` is a case; any other folder
is a group, the corpus's own folder included. The corpus's entries are groups, and any other group's are cases and
groups, nested at most two deep: a case is at `<group>/<name>/` or `<group>/<group>/<name>/`. A case is identified by
its **path**, its folder's from the corpus's: `levels/l3/known_dividend`. Groups are for a reader alone: nothing a
case means depends on the group it is in.

A group's folder holds its entries' folders, and:

| File | Written by | Holds |
|----|----|----|
| `index.yaml` | hand | A map: `title`, one line, as a contract's `label`; and `entries`, the names of the group's cases and groups, each once, in order: a reader's, and a docs page's. |
| `README.md` | hand | Optional: Markdown about the group, for a reader. A runner doesn't read it. |

A group's name is its folder's, and keeps the rules of a name ([Syntax](#syntax)).

### A case's folder

A case's folder is named by its contract's `name`, and holds:

| File | Written by | Holds |
|----|----|----|
| `contract.yaml` | hand | The case's `contract`: its value alone, with no `contract:` around it. The corpus requires its `name`, `label` and `description`, and its `name` is the folder's name. |
| `instances.yaml` | hand | The case's `instances`, where it has any: a map from each instance's name to its values. |
| `tests/<name>.yaml` | hand, then bless | A test: one invocation, and its expected outcome (below). No test is named `index`: that file is the tests' order. |
| `tests/index.yaml` | hand | Optional: the tests' order (below). |
| `README.md` | hand | Optional: Markdown about the case, for a reader. A runner doesn't read it. |
| `normalized.yaml` | bless | Read's output: [the tree](#the-tree), less its `invocations`; or `{outcome: invalid, problems}`, with read's problems. |
| `resolved.yaml` | bless | Resolve's output: `{outcome: valid, system}`, with [the system](#the-system), less its `invocations`; or `{outcome: invalid, problems}`, with resolve's problems. Absent when read has problems. |
| `compiled.yaml` | bless | What the results share: the case's level, its outcome, its signature, and, at each profile the case is pinned at, the determination, the template and the instances' outcomes (below). |

**The case document** is `contract.yaml`'s value as `contract`, `instances.yaml`'s as `instances`, and, as
`invocations`, an invocation for each test, in the tests' order: `{instance, shapes}`, from the test's `instance`
and `given`. Problems are reported at its paths, as for any case: `$case.invocations.<name>.shapes.a` is a test's
given shape `a`. A file that YAML can't read is `yaml`, at `$case`.

**A test** is `tests/<name>.yaml`:

| Key | Written by | Holds |
|----|----|----|
| `name` | hand | The test's name: its file's name, and its invocation's. Names are unique in a case. |
| `label` | hand | One line, as a contract's `label`. |
| `description` | hand | Optional: free text, as a contract's `description`. |
| `instance` | hand | The invocation's `instance`, where the case has instances. |
| `given` | hand | The invocation's `shapes`: the accepted shapes' values. |
| `resolved` | bless | The invocation as resolve gives it in the system. Absent when the case doesn't resolve. |
| `expect` | hand or bless | The test's outcome, an [invocation's outcome](#an-invocations-outcome), at every pinned profile where the test runs. Absent when it runs at none. |
| `except` | hand or bless | Optional: a map from a pinned profile's label to the test's outcome there, where it differs from `expect`. |

A test **runs** at a pinned profile when the determination there is `solvable` and its instance is `instantiated`,
or it has no instance. Where its instance is not `instantiated`, its outcome is `not_run`, which a test never
writes. A test's outcome is its claim: bless writes it for a new test, and never changes it.

**Order.** `tests/index.yaml`, where there is one, is a map whose `entries` are the names of every test, each once,
in order. With no index, the tests are in their names' order, compared as text by code point. Their order is the
invocations' order, and a docs page's.

**`compiled.yaml`:**

| Key | Holds |
|----|----|
| `level` | Present only when `valid`, and first: the case's [level](#a-cases-level). Bless writes it for a new case where a profile the reference implements solves the case, and otherwise the case's author does. Bless never changes it. |
| `outcome` | `valid` or `invalid`, as a [result](#the-document)'s. |
| `problems` | Present only when `invalid`: the case's problems. |
| `signature` | Present only when `valid`. |
| `profiles` | Present only when `valid`: a map from the label of each profile the case is pinned at, in profile order, to `{determination, template, instances}`, each as a result at that profile holds it. `instances` is present only when the case has instances. |

A **label** is a profile written as its level, then each of its extensions in the order of
[`levels.md`](levels.md#extensions), joined by `-`: `L2`, `L5-latent`. **Profile order** is by level, then by
the number of extensions, fewer first, then by the extensions as a sequence in that order: `L5`, `L5-monomial`,
`L5-latent`, `L5-monomial-latent`.

**A case's results.** The result at a pinned profile is its `profile`; `compiled.yaml`'s `outcome`, and `problems`
or `signature`; that profile's `determination`, `template` and `instances`; and, where the determination is
`solvable` and the case has a test, `invocations`: for each test, its `except` entry for the profile, or else its
`expect`, or `not_run` where it doesn't run. An `invalid` case is pinned at no profile: its result is the same at
every profile, and every runner compares it. A valid case's `outcome` and `signature` are the same at every
profile, so a runner compares them once: at the first pinned profile it runs, or, where it runs none, at its own.

### A case's level

A valid case's **level** is a profile that solves it, while no profile
[below](levels.md#language-levels) it does: its determination is `solvable` there, and nowhere below. `level` is
that profile's label, or `never`, where no profile solves the case ([`levels.md`](levels.md#outside-every-profile)).
Where two profiles solve the case and neither is below the other, with none below either solving it, the level is
either; bless writes the first in profile order.

**Pins.** A case's level is pinned where the reference reaches it. Then it is the lowest pin: every pin is at or above
it, and its determination is `solvable`. Otherwise, where the level is `never` or a profile the reference doesn't
reach, no pin is at or above it, none is `solvable`, and there is at least one: they show how far the profiles below
get. Either way, each pin's result changes from every pin below it: its determination, template or instances differ,
as results are compared ([Comparing results](#comparing-results)), so a `needs` or an `at` alone is no change.

**Tests.** A case that is `solvable` at a pin, where it has no instances or one of them is `instantiated`, has at
least one test: a call can run there.

**Proof.** A runner proves the level of each valid case as far as its own profile reaches. Where the level is a
profile at or below the runner's, the level must be pinned, and the runner determines the case at each profile
[immediately below](levels.md#language-levels) it, where the determination must be `beyond_profile`; its
determination at the level is a pin's, and compared as one. Otherwise, where the level is `never` or above the
runner's reach, the runner determines the case at its own profile, and the determination must not be `solvable`.
Since no profile below the runner's solves more than it does, that checks every profile the runner reaches, but not
the rest: the runner reports, with its counts, each such level as checked up to its own profile, never as proven.

### Checking the corpus

A runner first checks the corpus's own form, apart from any implementation:

- **Groups and indexes.** Each group has an `index.yaml`, a map with only `title` and `entries`, whose entries agree
  with its folders both ways: each entry names a case or group in it, and each case and group in it is named once. The
  corpus's entries are groups, and no group is more than two deep. `tests/index.yaml`, where there is one, is a map
  with only `entries`, which agree with the tests the same way. An index that YAML can't read breaks the form.
- **Files.** Each case's folder has `contract.yaml`, `normalized.yaml` and `compiled.yaml`, and `resolved.yaml`
  exactly when `normalized.yaml` holds no problems. A runner reads these, and each `tests/<name>.yaml`, under every
  guarantee, for the form alone; it compares them only as the kinds below say. Other files are not the corpus's, and
  are not read: a file or folder whose name begins with `.`, and, in a group's folder, a case's or its `tests/`, any
  file the layout doesn't name.
- **Names and text.** Each `name` is its folder's or its file's, each group's name keeps the rules of a name, and
  each `title`, `label` and `description` keeps the rules of [text](#contract); a contract's `label` and
  `description` are present, and a test's `label`.
- **Input read refuses.** `contract.yaml` and `instances.yaml` are the case's input: one that YAML can't read is the
  case's `yaml` problem, at `$case`, and its case is held to no other rule of its contract. Likewise a contract's
  `name`, `label` or `description` at which `normalized.yaml` holds a problem (its `at` is that key) is held to no
  rule.
- **Tests.** A test's file is a map with only the keys of its table above; a test's file that YAML can't read, or
  that is not such a map, breaks the form. A test has `expect` exactly when it runs at some pinned profile,
  `resolved` exactly when the case resolves (`compiled.yaml`'s `outcome` is `valid`), and an `except` key only for a
  pinned profile at which it runs. A case has a test where [its level](#a-cases-level) asks for one.
- **`compiled.yaml`** has the keys of its table above, `profiles` in profile order, and `instances` in a profile's
  entry exactly when the case has `instances.yaml`. `level` is a profile's label or `never`, and the pins keep the
  rules of [a case's level](#a-cases-level).

A folder that breaks any of these is a **malformed corpus**, which is a different failure from a wrong result.

A runner then compares what its implementation gives with the files, by structure ([Comparing
results](#comparing-results)), and reports each difference by its **kind**:

| Kind | A difference in |
|----|----|
| `index` | The corpus's own form, above. |
| `normalized` | `normalized.yaml`: read's output. Compared only under `stages`. |
| `resolved` | `resolved.yaml`, or a test's `resolved`: resolve's output. Compared only under `stages`. |
| `compiled` | `compiled.yaml`: the case's outcome, its signature, and each profile's determination, template and instances' outcomes. |
| `level` | The case's level: a determination that isn't `beyond_profile` immediately below it, or that is `solvable` at the runner's own profile ([A case's level](#a-cases-level)). |
| `outcome` | A test's outcome, and, for an accepted test, its witness and shapes. |
| `report` | A report, wherever it is: `problems`, `free`, a refusal's `check`, `at` and `value`, a rejection's `failures`, `forced` and `inadmissible`. Compared only under `diagnostics`. |

**Comparing a stage file**, `normalized.yaml`, `resolved.yaml` or a test's `resolved`, follows [Comparing
results](#comparing-results), with two differences: the keys of every map are compared in order too, since normal
form fixes their order and a `let`'s order is part of its meaning; and no key is skipped as an implementation's own,
since a stage file has none.

**Running a case by stages.** Under the `stages` guarantee, a runner, for each case:

1. reads the case document, and compares the tree, less its invocations, or read's problems, with
   `normalized.yaml`;
2. loads the tree from `normalized.yaml`, with each test's `instance` and `given` as its invocation, resolves it,
   and compares the system, or resolve's problems, with `resolved.yaml` and each test's `resolved`;
3. at each pinned profile, loads the system from `resolved.yaml`, with each test's `resolved` as its invocation,
   runs determine and every stage after it, and compares the result; and proves the case's level from the same
   system.

Where `normalized.yaml` holds problems, steps 2 and 3 don't run; where `resolved.yaml` holds problems, step 3
doesn't. So each stage is checked on the expected output of the one before it, and a disagreement points to one stage, even
where an earlier stage disagrees too. **Loading** takes a file as written: determine and the stages after it run on
the system the file holds, not on one its own resolve gives from the case. A loader that builds the system some
other way, such as by resolving again what the file holds, must give that same system, or report the file as one it
can't load. Without `stages`, each result is run from the case document alone.

### The tree

A tree is written as its case, in **normal form**: the case document that reading gives this tree from, and that
printing the tree gives back. So reading a printed tree gives the same tree, and printing it again gives the same
text. In normal form:

- the keys are in this page's order: `contract`, `instances`, `invocations`; in `contract`, `name`, `label`, `description`, `params`,
  `for_some`, `let`, `rules`, `requires`, `accepts`, `yields`; in a membership, `domain`, `ge`, `gt`, `le`, `lt`, `ne`, `mod`,
  `rem`, `witness`; in a declared requirement, `term`, the membership's keys, `when`; in a `let` map, `be`, then the
  membership's keys; in an invocation, `instance`, `shapes`. A section with no entries is left out, apart from
  `params` and `instances`, which are written whenever the case writes them, since `params: {}` is a case with
  parameters, and `for_some`, which is required;
- the entries of each named map are in the order written;
- each expression is written in its one form ([Writing an expression](#syntax)), and each number is written
  reduced, as a result writes it ([Writing YAML](#results));
- a membership is as written: a named class stays named, and `rem: 0` stays when written. Read expands nothing;
- an `$if` keeps the short form it is written in;
- a `label` or a `description` is the string as read. Its YAML style is each printer's own: a `description` is best
  written as a literal block scalar (`|`);
- an instance with problems is written as its YAML value, as written, so that reading the tree finds the same
  problems.

A tree file is itself a case, so any runner can read it. It holds no comments.

### The system

A system is a map. It names each node by its name or its written path, never by a `$n` sym, whose numbering is each
implementation's own. An **operand** is:

- a number;
- a parameter, a variable or a sym: its name;
- a written term: `{term: P}`, with `P` its term path;
- an accepted dim's given value: `{given: "$accept.<shape>[i]"}`;
- an opened division's quotient or remainder: `{quotient: P}` or `{remainder: P}`, with `P` the division's path.

A **binding time** is `constant`, `parameter` or `call` ([`stages.md`](stages.md), Binding times). A relation is
`[rel, a, b]`, with `rel` written as in an expression, and `a` and `b` operands. A **guard** is a relation
([`stages.md`](stages.md), resolve): a declared requirement's `when` item; an `$if`'s condition, its term's
`relation`, for the then branch, or that relation negated, for the else branch; or `[$lt, k, 0]` for the base of `$pow`,
with `k` the exponent's operand. A list of guards is outermost first, as a template writes them.

**Where an operand is written** follows from its place, so the file needs no path for a name or a number: an
accepted dim's expression is at the dim's path; an equality rule's sides at `.$eq[0]` and `.$eq[1]` of the rule; a
term's arguments at its steps, `.op[0]`, `.op[1]`, …; an `$if`'s condition's sides at `.$if[0].rel[0]` and
`.$if[0].rel[1]`, with `rel` its relation, and its branches at `.$if[1]` and `.$if[2]`; a sym's definition at its `let` entry, or at the entry's `be` when it has a membership, since then it is
written as a map; a declared requirement's term at its `term`, and its `when` item `i` at `when[i]`, with its sides
at `.rel[0]` and `.rel[1]`.

| Key | Holds |
|----|----|
| `params` | A map from each parameter to its membership, expanded. |
| `variables` | A map from each variable to its membership, expanded, with `witness: internal` when it is internal, by its own key or by the default. |
| `accepts` | A map from each accepted shape to its number of dims, in the order written. |
| `syms` | Each sym, in `let` order, as `{name, be, membership, time}`: its definition, an operand; its declared membership, expanded, present only when it has one; and its binding time. A declared membership is among the `requirements` too, unless resolve decides it. |
| `terms` | A map from the path of each compound term, an operator applied, a declared requirement's guards' among them, to the term: `{apply, args, time}`, with `apply` the operator as written and `args` its operands in order. An `$if` is `{apply: $if, relation, args, time}`, with its branches written out ([Operators](#operators)). A term of an opened division takes the value of its quotient or remainder ([`levels.md`](levels.md), L3), given as `value`, after `args`. Written in path order. |
| `yields` | A map from each yielded shape to the operands of its dims, in order. |
| `equations` | Each equation, as `{at, left, right}`: an accepted dim, at its path, with its given value on the left and its expression's operand on the right; an equality rule, at its path, with its two sides. Ordered by `at`. A rule or a declared requirement over constants alone is checked by resolve, and is in neither `equations` nor `checks`. |
| `divisions` | Each opened division, once, as `{at, dividend, divisor}`, at the path of its first term in path order ([`levels.md`](levels.md), L3): the first term's argument, as written, and its divisor, 1 for `$floor` and `$ceil`. A `$ceil`'s division is of the argument's negation: the term at `at` is a `$ceil`, which tells it from a `$floor`'s. Its defining equation, its range checks and the terms they need follow from it, and are not written. Ordered by `at`. |
| `checks` | Each check that is not a requirement, ordered by `at`: a variable's membership, `{at, of, membership}`, at its `for_some` entry; an accepted dim's, at the dim, of its given value, with `int_ge_1` expanded; a comparison rule, `{at, relation}`; a declared requirement, `{at, of, membership, when}`, with its guards, present only when it has some. |
| `requirements` | Every requirement that resolve doesn't decide itself, as `{at, of, membership, when, time}`: its operand, its membership expanded, its guards, present only when it has some, and the binding time it is checked at, `parameter` (an implied rule) or `call`. These are the operators' requirements, a sym's declared membership and a yielded dim's ([`stages.md`](stages.md), resolve). Ordered by `at`. |
| `instances`, `invocations` | The given values, as resolved: each instance's parameter values, or, for an instance with problems, the list of its problems, as an `invalid` instance's result gives them; and each invocation's `instance`, when it names one, and `shapes`, `{}` when it gives none, with numbers reduced. `instances` is present whenever the case writes it, as in the tree; `invocations`, only when the case has at least one. |

For example, the case

```yaml
contract:
  params: {tile: {domain: int_ge_1}}
  for_some: {h: {domain: int, ge: 1}}
  accepts: {x: [[$add, [$mul, h, tile], 2]]}
  yields: {y: [[$div, 64, tile]]}
instances:
  t32: {tile: 32}
```

resolves to

```yaml
outcome: valid
system:
  params: {tile: {domain: int, ge: 1}}
  variables: {h: {domain: int, ge: 1}}
  accepts: {x: 1}
  syms: []
  terms:
    "accepts.x[0]": {apply: $add, args: [{term: "accepts.x[0].$add[0]"}, 2], time: call}
    "accepts.x[0].$add[0]": {apply: $mul, args: [h, tile], time: call}
    "yields.y[0]": {apply: $div, args: [64, tile], time: parameter}
  yields: {y: [{term: "yields.y[0]"}]}
  equations:
    - {at: "accepts.x[0]", left: {given: "$accept.x[0]"}, right: {term: "accepts.x[0]"}}
  divisions: []
  checks:
    - {at: "accepts.x[0]", of: {given: "$accept.x[0]"}, membership: {domain: int, ge: 1}}
    - {at: for_some.h, of: h, membership: {domain: int, ge: 1}}
  requirements:
    - {at: "yields.y[0]", of: {term: "yields.y[0]"}, membership: {domain: int, ge: 1}, time: parameter}
    - {at: "yields.y[0].$div[1]", of: tile, membership: {domain: rat, gt: 0}, time: parameter}
  instances:
    t32: {tile: 32}
```

`[$div, 64, tile]` reads no variable, so its division is not opened. The example is written compactly, in flow style;
an implementation's layout may differ, since a stage file is compared by structure, not as text ([Comparing a
stage file](#checking-the-corpus)).

## Comparing results

Two results are compared by structure:

- numbers by their value, so `10`, `"10"` and `"20/2"` are equal. No position that holds a string other than a
  number can hold a number atom, so a comparer may compare any YAML integer or number-atom string as a number;
- maps by their keys, whatever their order;
- lists in order;
- everything else exactly.

Fields that this page marks as for information only are skipped. An implementation may add its own messages or
detail under keys starting with `x_`, in a map whose keys this page fixes. They are skipped too. A map keyed by
names or paths, such as a witness, a shape map or an instance's values, has no such key, since a name may start
with `x_`.

**Guarantees.** A result in the corpus holds the reference's outcomes and reports. A runner compares the parts its
implementation guarantees ([`stages.md`](stages.md), Outcomes and reports), and skips the others:

| Without | These are skipped |
|----|----|
| `diagnostics` | The reports: `problems`, an `invalid` case's or instance's; an `undetermined` determination's or an `unsolvable` instance's `free`; a `refused` instance's `check`, `at` and `value`; a `rejected` invocation's `failures`, `forced` and `inadmissible`. |
| `pruning` | Every `pruned` mark in `template`. |
| `stages` | The determination's `cases`, and the stage files, `normalized.yaml`, `resolved.yaml` and each test's `resolved`: without `stages`, a runner compares none of them, reads them only for the corpus's form, and runs each result from its case alone ([Checking the corpus](#checking-the-corpus)). |

Everything else is an outcome, and is compared whatever the guarantees. A runner reports which guarantees it ran
with, so that a result compared without one is never mistaken for one compared in full.

## Examples

The spec's examples are cases of the conformance corpus, each a case's folder
([`conformance/README.md`](../conformance/README.md)). Each level's opens its group under
[`conformance/levels/`](../conformance/levels/):

- [`all_features/`](../conformance/examples/all_features/) uses every feature of this page in one case; its
  [`compiled.yaml`](../conformance/examples/all_features/compiled.yaml) gives its level, `L2 + latent`.
- [`ground/`](../conformance/levels/l0/ground/) is a case that L0 solves whole, with refused and instantiated
  instances, and accepted, rejected and unrun tests; its level, in
  [`compiled.yaml`](../conformance/levels/l0/ground/compiled.yaml), is `L0`.
- [`inversion/`](../conformance/levels/l1/inversion/) is a case that needs L1: inversion, a determinacy condition, a
  requirement checked at the call, and the reference determination; its level is `L1`.
- [`blocks/`](../conformance/levels/l2/blocks/) is a case that needs L2: blocks, a block condition, a block over a
  call-time value, and a surplus equation; its level is `L2`.
- [`divisions/`](../conformance/levels/l3/divisions/) is a case that needs L3: an opened division, solved for its
  quotient and remainder, then for its dividend's variable, with a determinacy condition; divisions bound with their
  dividends; and a remainder out of its range. Its level is `L3`.
- [`piecewise/`](../conformance/levels/l4/piecewise/) is a case that needs L4: an `$if` split over a parameter, with a
  determinacy condition in one case; an `$abs` split over a call-time value, with one case that holds, two that do,
  none with a failure they share, and none with nothing shared; and a `$max` evaluated forward. Its level is `L4`.
- [`powers/`](../conformance/levels/l5/powers/) is the example of [`levels.md`](levels.md), L5: a root and a log, and a
  value with none of each. Its level is `L5`.

## Not covered yet

- **Partly given shapes**, where only some of an accepted shape's dims are known, and symbolic given values, as in
  fdl's flow validation ([#6](https://github.com/zspacelabs/caliper-contracts/issues/6)). The solve is still forward.
- **Rank variables and ellipsis dims.**
