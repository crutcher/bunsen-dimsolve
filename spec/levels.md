# Language Levels

> **Status: draft proposal.** This page groups the expression features of
> [#3](https://github.com/zspacelabs/caliper-contracts/issues/3) and the solver families of
> [#1](https://github.com/zspacelabs/caliper-contracts/issues/1) into levels that can be implemented one at a time. Each
> open question it depends on is marked, with its issue.

A **level** is how much an implementation solves: which terms its determination may invert, open or split, and how
([What a level cuts](#what-a-level-cuts)). It never limits what the implementation reads: every implementation
reads, resolves and evaluates forward the whole language, at every level. Levels are cumulative: L*n* includes
everything in L*n−1*. An **extension** is a named capability, outside the series, that
an implementation may add on top of a level it requires.

An implementation's **profile** is its level plus its extensions. For example: `L2 + latent`.

One profile is **below** another when its level is no higher and each of its extensions is the other's too: `L2` is
below `L2 + latent` and `L3`, and neither of those is below the other. A profile solves every contract that a profile
below it solves. The profiles **immediately below** a profile are the one with each of its extensions dropped, one at
a time, and the one a level lower with all of its extensions, where they still have the level they require
([Extensions](#extensions)). So `L5 + latent` has `L5` and `L4 + latent` immediately below it, `L2 + latent` only
`L2`, since `latent` requires L2, and `L0` none.

## Principles

- **One meaning.** Forward evaluation is total, apart from an operand outside the membership its operator puts on
  it, such as a divisor of 0 ([`format.md`](format.md), Operand memberships), and the same at every level. An
  expression has the same value in every implementation, whatever its profile. A higher level adds solving power:
  terms it may invert, open or split.
- **Every solve that accepts agrees.** Where a solve says no may differ between levels, and between strategies: at
  determine, as beyond profile or undetermined; at instantiate; or at the call. But a solve accepts only with the
  input's one solution: its witness is the only public witness that satisfies the contract for that input. So any
  two solves that accept one contract and one input, at any levels and by any strategies, give the same witness.
  From L1 to L3 this follows from each step: every inversion, block and division a level performs has exactly one
  result where its requirements hold, so every solution takes the values the solve takes. With cases (L4), it
  follows from accepting only when every other case is refuted.
- **Solvability depends on what is bound, not only on the syntax.** Within a profile, whether an expression can be
  solved depends on what is bound when it is reached (#3). For example, `h * w * c` with `w` and `c` bound is
  solvable at L1. So a level does not classify expressions. It sets which inversions the solver performs, and any
  operator may appear wherever forward evaluation reaches it from values already bound.
- **Three outcomes, never mixed up.** For a contract and an input, an implementation returns one of:
  - **accepted**: the witness and the evaluated shapes;
  - **rejected**: the input fails a check on the way the solve takes, or the solve can't show that its witness is
    the only one, and the diagnostic names the origin term;
  - **beyond profile**: the contract needs a level or an extension that the implementation lacks, and it names
    which.

  An unsatisfiable input is *rejected*. A solve the implementation can't perform is *beyond profile*.
- **Static where possible.** At every level, whether a contract is within the profile is decided before any input
  or parameter value is seen, at the *determine* stage ([`stages.md`](stages.md)).
- **Forward only.** A contract is solved from its parameters and its accepted shapes to its yields, never the
  reverse ([`stages.md`](stages.md), rule 3). Solving means finding the variables from the accepted dims; the
  yields are then evaluated.

## What a level cuts

- **The whole language at every level.** Reading, resolving, forward evaluation and the operators' requirements are
  the same at every level ([`format.md`](format.md), [`stages.md`](stages.md)): every operator and every relation,
  with its requirements. So is everything that follows from them alone: the problems, the signature, the implied
  rules, and the requirements of the complete template. A level cuts only the determination, and so the solves
  that invoke runs.
- **An operator's level.** Each operator and relation has the level that introduces it ([`format.md`](format.md),
  Operators): the level from which the determination may invert, open or split a term that applies it. The
  operators of L0 are inverted from L1.
- **Above the level, forward only.** The determination at a level never inverts, opens or splits a term whose
  operator is above the level, and never binds an unknown through one. Such a term is evaluated forward, where
  every unknown it reads is bound. An equation that reads one only through values bound is a check, as at L0.
  A division's quotient and remainder are bound with its dividend, at every level (L3).
- **Stuck above the level.** When the determination ends with unknowns unbound, after every round, block and split
  its level performs, and an equation that defines none reads one of them through a term whose operator or relation
  is above the level, the contract is beyond profile. Its `needs` is the highest such level, and its `at` the first
  such equation in path order, both for information only ([`format.md`](format.md)). The equations are the accepted
  dims and the equality rules. A `let` definition always defines its sym (L0), so it is never such an equation: it
  counts through the equations that read its sym, which read what it reads. With `let: {sq: [$pow, w, 2]}` and
  `rules: {r: [$eq, h, [$abs, sq]]}` at L1, the contract is stuck at `rules.r`; a `let` that no equation reads
  leaves what it reads free. A comparison rule is a check, never an equation, since no
  level solves from it (L4), so the rounds are never stuck on one; nor on a declared requirement or a yielded dim.
  This is decided before the under-determined part (L1): the contract is not `undetermined` at a level that could
  not solve through all it reads. With `x: [[$abs, [$sub, w, 4]], [$pow, w, 2]]`, L4 splits the `$abs`, which binds `w` in each
  case, and `x₁` is a check: L4 solves it, though it writes `$pow`.

For example, `x: [h, w, [$max, h, w]]` with `yields: {y: [[$abs, [$sub, h, w]]]}` is solved at L0: `h` and `w` are read
directly, `x₂` is a check, and `y₀` is evaluated forward. `x: [[$abs, [$sub, w, 4]]]` is beyond profile below L4, which
splits the `$abs` into its two cases.

## The running example

```
for_some:  b, h_win, w_win, c in [1, ..)
such_that: tile = 32
accepts:   a: [b, (h_win * tile) + 2, (w_win * tile) + 2, c]
yields:    b: [b, h_win, w_win, c * 8]
```

The solve binds `a`'s dims. Its schedule is `b := a₀`, `h_win := (a₁ − 2) / tile` with an integrality check,
likewise `w_win`, and `c := a₃`; then `b` is evaluated, and the memberships checked. It needs L1, for the
inversions of `h_win` and `w_win`, so at L0 it is beyond profile. With `a: [b, h_win, w_win, c]` instead, every
variable is read directly, and L0 solves it.

## Levels

### L0: Ground evaluation

The smallest complete solver. It runs the whole pipeline (parse, purify, evaluate, check, diagnose), with no
inversion.

- **Values and memberships:** exact rationals (#2). Memberships are ℤ, ℚ and intervals of either, with open
  bounds allowed (`[1, ..)`). Dim positions are implicitly ℤ ∩ [1, ∞).
- **Operators:** the whole language, evaluated forward only ([What a level cuts](#what-a-level-cuts)). The operators
  L0 introduces are integer and rational literals; variable and sym names; `$add`, `$sub`, `$neg`, `$mul`,
  and exact `$ratio`, between any expressions, nested to any depth; and the relation `$eq`.
- **Binding:** a variable is bound only by a **direct read** (an accepted dim whose expression is that variable
  alone, so `b := a₀`), or by an **equality rule** with the variable alone on one side, `[$eq, x, e]` or `[$eq, e, x]`, whose
  other side reads, directly or through syms, only constants, parameters and variables already bound.
- **Reference determination** ([`stages.md`](stages.md), invoke): which equation defines each variable, chosen in
  rounds:
  - round 0 binds each variable that an accepted dim reads directly, from the first such dim in path order;
  - each later round binds each variable still unbound that an equality rule can bind from the variables bound
    in earlier rounds, from the first such rule in path order.

  Paths are in **path order** when compared as text, by code point, as a result orders `at`
  ([`format.md`](format.md)): `x[10]` comes before `x[2]`, and a shape named `a` before one named `x`, whatever
  the order they are written in.

  An accepted dim or an equality rule that binds no variable is a check, and so is the defining equation of an
  opened division ([L3](#l3-quasi-affine)) whose quotient and remainder are bound with its dividend, as they are at
  L0. A `let` definition always defines its sym, and is never a check. For example, with
  `accepts: {x: [b, b, n]}` and `rules: {wide: [$eq, w, [$mul, 2, n]]}`, round 0 binds `b := x₀` and `n := x₂`, and round 1
  binds `w` by `wide`. `x₁` is a check: given `x: [2, 3, 5]`, the invocation is rejected, with one failure:
  `equality` at `accepts.x[1]`, with the value `2`.
- **Solving:** none. Every other equation is evaluated forward and becomes a check.
- **Rejections:** a failed membership, including one an operator puts on an operand, or a failed equality. Each
  carries the origin term and the values that reached it.
- **Beyond profile:** an unknown that L0 cannot bind; an internal variable the rounds leave unbound, which needs the `latent` extension. A
  contract not stuck above L0 ([What a level cuts](#what-a-level-cuts)) names `needs` L1, at the path of an unknown
  it leaves unbound, such as the variable's entry in `for_some`. Both are for information only.

### L1: Triangular inversion

The committed *triangular* family: each variable is defined by one equation, from values already bound.

- **Operators:** none new: it inverts L0's.
- **Inversion:** an equation **defines** an unknown when the unknown occurs in it once, counting through syms;
  every other variable it reads is bound; and each operator on the way down from the equation's side to the
  unknown can be inverted for it. By the conditions in #3:
  - `$add`, `$sub` and `$neg`: always;
  - `$mul`: when every other factor is nonzero;
  - `$ratio`, with the unknown in the numerator: when the divisor is nonzero. That is the operator's own requirement,
    and is decided as one: over parameters, it is an implied rule; at a call, a failure taints the unknown too;
  - `$ratio`, with the unknown in the divisor: when the numerator is nonzero.

  Each other "nonzero" is a requirement, `rat_ne_0`, on an operand: an other factor, or the numerator. It is decided
  at the earliest stage at which its value is known ([`stages.md`](stages.md), rule 1):
  - **constant:** a zero means that the equation never defines the unknown;
  - **parameter:** it is a **determinacy condition**, which determine publishes and instantiate checks
    ([`stages.md`](stages.md));
  - **call:** invoke checks it. A zero fails as `membership` at the operand, with the value 0, as an operator's
    requirement does.

  With the unknown in the divisor, the value that the quotient must take must be nonzero too, or no value of the
  unknown satisfies the equation, as long as the numerator is nonzero: `0/h = 0` holds for every `h`. This is
  decided at the earliest stage that has the quotient's value and the numerator's, too: when both are constant, a
  zero means that the equation never defines the unknown; when both are known at instantiate, the instance is
  `refused`, as vacuous, with the quotient's term path as its `at`; otherwise, at a call, it fails as `membership`
  at the quotient's term path, with the value 0. A numerator that is 0 fails its own requirement, above.

  The requirements are checked on the way down, from the equation's side to the unknown, and the way stops at the
  first step where some fail: each that fails there is reported, unless it reads a tainted value
  ([`stages.md`](stages.md), invoke). The values on the way down are call-time, so their bound is checked at the
  call, even where the value at the top is known at instantiate.

  A condition is listed once for its operand's path, however many inversions step past it; when it fails, every
  variable defined through it is free.

  An unknown that occurs more than once in an equation is not inverted at L1. When the equation is affine in it,
  it is a block of one equation, at L2.
- **Reference determination:** lowest level first. L0's rounds run until a round binds nothing. Then one round of
  inversion binds each variable still unbound that some equation defines from the variables bound in earlier
  rounds, from the first such equation in path order. Then L0's rounds run again, and so on, until a round of inversion binds
  nothing. A contract that L0 solves gets the same determination at L1, and so the same outcomes.

  For example, with `accepts: {a: [b, [$add, x, b]]}` and `rules: {twice: [$eq, x, [$mul, 2, b]]}`, `b := a₀`, then L0 binds
  `x` by `twice`, though `a₁` comes first in path order and could be inverted for it. `a₁` is a check.

  **Round numbers.** Round 0 is the direct reads, and is numbered 0 even when it binds nothing. Each later round,
  L0's or inversion's, takes the next number only when it binds something.
- **Scheduling** (#4): the rounds give a block-lower-triangular order, in which each block is a single equation.
  The equations that define no variable are `equality` checks. Each assignment is followed by its variable's
  membership check, which checks its exactness too: `h_win` must be an integer.
- **Undetermined:** when the rounds leave variables unbound, and are not stuck above the level
  ([What a level cuts](#what-a-level-cuts)), determine takes the Dulmage–Mendelsohn decomposition
  of the equations that define none (the accepted dims and the equality rules: an opened division's defining
  equation is not among them below L3), and the unbound variables, with an edge wherever an equation reads a
  variable. The variables of its under-determined part outnumber the equations they occur in, so the accepted
  shapes don't determine them: the determination is `undetermined`, with these variables as `free`.
- **Beyond profile:** unbound variables, with no under-determined part: a block of more than one equation, or an
  unknown that occurs more than once in its equation (L2 or later).

### L2: Simultaneous affine systems

The committed *linear* family: blocks of equations solved together, by exact rational elimination.

- **Operators:** none new: it inverts L0's.
- **Affine equations:** an equation is **affine** in the unbound variables when each occurs in it only under `$add`,
  `$sub`, `$neg`, `$mul` with at most one factor that holds an unbound variable, and `$ratio` with none in its divisor, counting
  through syms. It is then `Σ cᵥ·v + d = 0`, its left side less its right. Each **coefficient** `cᵥ` and the rest
  `d` read only constants, parameters, bound variables and accepted dims. A variable that occurs more than once has
  the sum of its coefficients. A term that reads only constants is its value, as at resolve: `[$max, 1, 2]` is 2, not a
  symbol. A power in a coefficient follows L5's rule for coefficients (Coefficients), at every level from L2. A
  coefficient with no value as a rational function, such as `1/(k − k)` in `[$ratio, w, [$sub, k, k]]`, makes
  its equation not affine.
- **Rank:** the rank of a set of affine equations, in the unbound variables, is taken over the values they read
  treated as symbols: each coefficient is a rational function of the parameters and bound variables it reads, and
  the rank is exact, by polynomial arithmetic. No values are guessed.
- **A round of blocks.** When L1's round binds nothing, determine takes the affine equations that define no
  variable, in path order, and keeps each that raises their rank: the first **basis**. It takes the
  Dulmage–Mendelsohn decomposition of the basis and the unbound variables, with an edge wherever a coefficient is
  not 0, and the block-lower-triangular order of its well-determined part. Each **block** there that reads, among
  the unbound variables, only its own, binds its variables, from its equations, in path order of their first
  equations. Then L0's rounds run again, and so on (L1, Reference determination). A block of one equation is an
  unknown that occurs more than once in it, or that L1 can't invert.

  An equation **reads** a variable here as at every level: where the variable occurs in it, counting through syms,
  whatever its coefficient. So `[$add, w, [$mul, 0, h], 1]` reads `h`, and binds `w` only once `h` is bound: with
  `accepts: {a: [[$add, h, [$mul, k, w]], [$add, w, [$mul, 0, h], 1]]}`, no round binds either, and the contract is beyond profile.

  For example, with `accepts: {a: [[$add, h, w], [$add, h, w], [$sub, h, w]]}`, the basis is `a₀` and `a₂`: `a₁` adds no rank. The
  block `{a₀, a₂}` binds `h` and `w`, and `a₁` is a check.
- **Solving a block** is exact rational elimination, given every value its equations read. Each variable it binds
  reads all of them, so it is tainted when any is, and its membership checks its integrality.
- **Determinacy:** a block is nonsingular over its coefficients as symbols. Whether it is nonsingular for given
  values is decided at the earliest stage at which that is known ([`stages.md`](stages.md), rule 1): the stage of
  its determinant's numerator, with the determinant as a rational function in lowest terms. That is constant when
  the numerator is a constant, and otherwise the latest stage of what it reads. So coefficients `[$add, k, [$sub, n, n]]` and
  `[$ratio, [$mul, k, n], n]`, which are `k`, are known at instantiate, though each is written with a variable bound at the
  call; and a determinant `k/n` is decided at instantiate, since its denominator is nonzero by `$ratio`'s requirement.
  - **constant:** it always is;
  - **parameter:** unless its determinant is a nonzero constant, it is a **block condition**, a determinacy
    condition that determine publishes. Where instantiate finds the block singular, the instance is unsolvable,
    with the block's variables free, and those defined from them;
  - **call:** invoke checks it. A singular block fails as `determinacy` at the first of its equations in path
    order, with no value, and its variables are tainted.

  A divisor inside a coefficient is nonzero by its operator's requirement, which is decided as one: over
  parameters, it is an implied rule; at a call, a failure taints the block's variables too.
- **Undetermined:** when no round binds more, determine takes the Dulmage–Mendelsohn decomposition of the first
  basis of the affine equations left, with an edge wherever a coefficient is not 0, together with the equations
  left that are not affine, with an edge wherever one reads a variable. Its under-determined part gives
  `undetermined`, with `free` its variables. Since L2 sees rank, a contract's `free` can differ between levels:
  `accepts: {a: [[$add, h, w], [$mul, 2, [$add, h, w]], [$add, u, v]]}` leaves `u` and `v` free at L1, and `h`, `u`, `v` and `w` at L2,
  where `a₁` adds no rank.
- **Beyond profile:** unbound variables with no under-determined part, when no round binds more: products of unknowns,
  which only `monomial` takes, or worse.

### L3: Quasi-affine

Class B of #3: `$div`, `$mod`, `$floor` and `$ceil`, solved by opening each division into a quotient and a remainder.

- **Operators:** `[$div, e, c]`, `[$mod, e, c]`, `[$floor, e]` and `[$ceil, e]`, with the floored convention. A divisor `c`
  must be positive: that is the operator's own requirement, `rat_gt_0` ([`format.md`](format.md)).
- **Forward:** always.
- **Divisions.** Dividing a **dividend** `e` by a divisor `c` gives a **quotient** `k` and a **remainder** `m`, with
  `e = c·k + m`, `k` an integer and `0 ≤ m < c`. `[$div, e, c]` is the quotient, and `[$mod, e, c]` the remainder.
  `[$floor, e]` is the quotient of `e` by 1, and `[$ceil, e]` is the negation of the quotient of `[$neg, e]` by 1.
  Terms whose dividends are the same expression, as written, and whose divisors are too, are of one division:
  `[$div, h, 32]` and `[$mod, h, 32]` share their quotient and remainder, and `[$floor, x]` is `[$div, x, 1]`. A division's
  **first term** is the first of its terms in path order.
- **Opening.** A division is **opened** when its dividend reads a variable and its divisor reads none. Its
  quotient and remainder are then **unknowns**, as the variables are, and every term of it reads them, not its
  dividend: in `[$add, [$div, h, 32], w]`, the term `[$div, h, 32]` reads the quotient. Its **defining equation**,
  `e = c·k + m`, joins the equations, at the path of its first term's first argument (`.$div[0]` or `.$mod[0]`). A division that is
  not opened is evaluated forward, as at L2: an unknown under it is not solved through it.
- **Reference determination:** lowest level first. The rounds of L0, L1 and L2 run as before, over the variables.
  An equation that reads a quotient or a remainder not yet bound defines nothing. An opened division whose dividend
  is bound, and whose quotient and remainder are not, is bound with it, in the same round: its quotient and
  remainder are computed forward, and its defining equation holds: it binds nothing, so it is among the checks
  ([`format.md`](format.md)), one that never fails. When a round of blocks binds nothing, the quotients and remainders join the variables as
  unknowns, and the rounds go on, L0's, inversion and blocks, with the defining equations among the equations,
  until a round of blocks binds nothing again.

  For example, with `accepts: {a: [[$div, h, 32], [$mod, h, 32]]}`, the rounds over the variables bind nothing. Then a
  round of inversion binds the quotient by `a₀` and the remainder by `a₁`, and L0's next round binds `h` by the
  defining equation, `h = 32·k + m`. With `accepts: {a: [h, [$div, h, 32]]}`, round 0 binds `h`, the division is bound
  with it, and `a₁` is an `equality` check, as at L2.
- **Ranges.** A quotient or a remainder that an equation or a block binds is checked when it is bound, before
  anything reads it: the quotient must be an integer, and the remainder must lie in `[0, c)`. A failure is
  `membership`, and taints it. It is at the first term that writes the quotient (a `$div`, `$floor` or `$ceil`) or the
  remainder (a `$mod`), with that term's value; or, when none writes it, at the division's first term, with the
  quotient's or the remainder's value. Given `[3, 40]` above, the remainder fails at `a₁` with 40, and `h`, which
  reads it, is not reported.
- **A defining equation that defines nothing** is checked, as other equations are: a failure is `equality` at its
  path, with the value of its dividend.
- **Undetermined:** as at L2, over the unknowns, quotients and remainders included, when they have joined. When the
  under-determined part holds only variables, the determination is `undetermined`, with them as `free`. When it holds a
  quotient or a remainder, the accepted shapes leave a stride family, which the quotient's integrality and the
  remainder's range may still pin (`[$floor, h]`, with `h` an integer, is `h`). L3 doesn't decide that: the contract
  is beyond profile, needing `propagate`. With `accepts: {a: [[$div, h, 32]]}` alone, the quotient is bound, and `h`
  and the remainder are left.
- **Beyond profile:** unknowns left unbound with no under-determined part, as at L2: `monomial`, or worse. A
  division whose divisor reads a variable is not opened, so `[$div, h, w]` with `w` bound defines nothing.
- **Results** name no quotient or remainder: a witness, `free`, and a block condition's `variables` hold only
  variables. A block condition's `block` lists a defining equation by its path.

### L4: Piecewise quasi-affine

Class C of #3: `$min`, `$max`, `$abs` and `$if`, solved by splitting into cases.

- **Operators:** `[$min, e₁, …, eₙ]` and `[$max, e₁, …, eₙ]`, with two arguments or more; `[$abs, e]`; and `[$if, p, e₁, e₂]`,
  with its short forms ([`format.md`](format.md)), where `p` is a relation. Each is a **piecewise term**.
- **Relations:** `$lt`, `$le`, `$gt`, `$ge` and `$ne`, in rules, in declared requirements' guards, and as an `$if`'s
  condition. A comparison rule is only ever a check: no value is solved from it. `$ne` gives no bound either, so
  determine, bounds and propagation may ignore it.
- **Forward:** always.
- **Pieces.** A piecewise term is one of its **pieces** wherever that piece's **guards** hold. The guards of one
  term's pieces never hold together, and one piece's always hold:
  - `[$if, p, e₁, e₂]` is `e₁` where `p` holds, and `e₂` where its negation does: `[$lt, a, b]` negates to `[$ge, a, b]`,
    and `[$eq, a, b]` to `[$ne, a, b]`;
  - `[$min, e₁, …, eₙ]` is `eᵢ` where `eᵢ` is less than each argument before it, and no greater than each after it, so
    that a tie goes to the first: `[$min, a, b]` is `a` where `[$le, a, b]`, and `b` where `[$lt, b, a]`;
  - `[$max, e₁, …, eₙ]` likewise, with greater for less: `[$max, a, b]` is `a` where `[$ge, a, b]`, and `b` where `[$gt, b, a]`;
  - `[$abs, e]` is `e` where `[$ge, e, 0]`, and `[$neg, e]` where `[$lt, e, 0]`.
- **Inversion:** none through a piecewise term. An equation that reads one over an unknown not yet bound defines
  nothing through it, and is not affine in that unknown.
- **Reference determination:** lowest level first. L3's rounds run as before, and a piecewise term whose operands
  are bound is evaluated forward. When they bind nothing more, and the unknowns left have no under-determined part
  (Undetermined, below), the first piecewise term in path order that reads an unknown not yet bound, and that an
  equation defining nothing reads, directly or through syms, is **split**. There is a **case** for each of its
  pieces: in it, the term is that piece, and the piece's guards are checks. A piece with a guard that is false of
  constants is dropped, with its case, and a guard that is true of constants is left out of its piece's guards, as
  resolve leaves one out of a requirement's guards ([`stages.md`](stages.md)). When one piece is left, the term is
  that piece, as it is where forward evaluation reaches it, and no split is made: no case has a choice from it. Its
  guards are then all true of constants, since dropping every other piece needs constant arguments, so none is
  lost. A guard that a later split repeats is written again, in its place in split order. In
  each case, the rounds go on from the bindings made so far, and split again when they
  are stuck, so the cases form a tree. A case's **choices** are the pieces chosen on the way to it, in split
  order, and cases are in **case order**: by their choices, each split's pieces in the order above.

  For example, with `accepts: {x: [[$abs, [$sub, w, 4]]]}`, the rounds bind nothing, and the `$abs` term is split. In the
  first case, it is `[$sub, w, 4]`, with the guard `[$ge, [$sub, w, 4], 0]`, and L1 binds `w = x₀ + 4`. In the second, it is
  `[$neg, [$sub, w, 4]]`, with the guard `[$lt, [$sub, w, 4], 0]`, and `w = 4 − x₀`. With `accepts: {x: [h, [$max, h, 1]]}`, round 0
  binds `h`, the `$max` is evaluated forward, and `x₁` is an `equality` check, as at L3.
- **Guards** are checked at the earliest stage that has the values they read ([`stages.md`](stages.md), rule 1):
  of constants, at determine, as above; of parameters, at instantiate, where a case with a false guard is dropped
  from the instance; otherwise at invoke. A false guard is reported as `rule`, at its piecewise term, with no
  value.
- **At a call,** every case of the instance runs. A case is **taken** unless one of its guards is false of the
  values it computes, tainted or not; a guard with a side that has no value doesn't decide. A case's guards are
  evaluated on its own values: in it, every piecewise term split in it is its chosen piece, whether that split
  comes before or after the one whose guard is evaluated. A case **holds** when
  it is taken and none of its checks fails.

  A failure **refutes** its case when every solution in the case would fail it too. Most failures do: a failed
  check on the boundary reads only clean values, and a clean value is the one every solution in the case takes. A
  failure is **undecided** when it says only that the case's way can't be followed, not that the case has no
  solution:
  - a `membership` failure of a requirement that an inversion adds, and that is not its operator's own: the other
    factor of a `$mul`, the numerator of a `$ratio` whose divisor holds the unknown (L1), or a power's exponent
    or base (L5). Where it fails, the equation no longer pins the unknown: `h·w` with `w = 0` says nothing of `h`;
  - with the unknown in a `$ratio`'s divisor, the failure of the quotient's value to be nonzero, at the same step
    as a failure of its numerator: `0/h = 0` holds for every `h`. Where the numerator is nonzero, a zero quotient
    refutes, since no value of the unknown gives it;
  - a `determinacy` failure of a singular block (L2), which may have no solution or many.

  A taken case that doesn't hold is **refuted** when a failure on its boundary refutes it, and **undecided** when
  every failure on its boundary is undecided. A case that is not taken is refuted. Then:
  - when one case holds and every other is refuted, the invocation is accepted, with its witness;
  - when several hold, it is rejected, with one failure: `determinacy`, with no value, at the piecewise term
    where the first two of them in case order part, the term whose split gave them different pieces;
  - when one holds and another is undecided, it is rejected, with one failure: `determinacy`, with no value, at
    the piecewise term where the case that holds and the first undecided case in case order part. An undecided
    case may hold another solution, so the solve can't show that the witness is the only one;
  - when none holds, it is rejected, with the failures on the boundary that every taken case reports, or, when
    no case is taken, that every case reports. A failure that every case reports doesn't depend on the split, and
    is reported as at L3;
  - when none holds and no failure is shared, it is rejected with one failure: `cases`, with no value, at the
    piecewise term of the first split, in split order, at which the taken cases' pieces differ, or, when no case
    is taken, at which any cases' pieces differ. With it, `forced` gives each public
    variable whose clean values in the taken cases are one value, with that value, and `inadmissible` the
    public variables with a clean value in no taken case. When no case is taken, both are empty.

  An undecided case may hold a solution whose values its way didn't reach: there, a public variable with no clean
  value may take any value, so it is neither forced nor inadmissible. Every value of a case that holds is clean,
  so a variable's value in any solution is among its clean values, or any value where an undecided case leaves it
  without one: a forced variable can have no other value, and an inadmissible one has none. The rejection names the variables
  the call fixes, and leaves the rest of the diagnosis to its reader, who has the contract and the given values.
  An implementation may add each case's own failures, under a key starting with `x_` ([`format.md`](format.md),
  Comparing results).

  In the `$abs` example above, with `w: {domain: int, ge: 1}`, `x: [5]` gives `w = 9` in the first case, and
  `w = −1` in the second, which fails `w`'s membership: the first alone holds, and `w` is 9. `x: [3]` gives
  `w = 7` and `w = 1`, which both hold: the invocation is rejected, with `determinacy` at `x₀`. With
  `w: {domain: int, ge: 10}`, `x: [3]` gives `w = 7` and `w = 1`, which fail `w`'s membership with different
  values: the invocation is rejected with `cases` at `x₀`, nothing forced, and `w` inadmissible.

  For example, with `c: {domain: int}`, `h: {domain: int, ge: 1}` and
  `accepts: {x: [[$abs, [$add, c, 2]], [$pow, h, c], [$sub, [$mul, h, [$add, c, 4]], [$mul, 3, c]]]}`, given
  `x: [2, 1, 12]`, the cases give `c = 0` and `c = −4`. At L4, `h` is inverted from `x₂`: the first case holds,
  with `h = 3`, and in the second the factor `c + 4` is 0, which is undecided. At L5, `h` is inverted from `x₁`,
  first in path order: the first case's exponent `c` is 0, which is undecided, and the second holds, with `h = 1`.
  Both `{c: 0, h: 3}` and `{c: −4, h: 1}` satisfy the contract, and at each level the call is rejected with
  `determinacy` at `x₀`: neither level can show its witness is the only one.
- **Determinacy.** A determinacy condition or a block condition of an inversion or a block bound after a split
  holds in its case: it is published with the guards of the splits before it, as its `when`, in split order, and
  only once for each `when`. At instantiate, a condition is checked in each case that is not dropped. A guard that
  reads a call-time value drops no case there: its case's conditions are checked, though calls outside the guard
  never reach them. When one fails in any case, the instance is unsolvable, as at L1, and its `free` variables are
  the union, over the cases where one fails, of the public variables each leaves free. A case in which a quotient
  that must be nonzero is 0, with its numerator known at instantiate, holds for no input (L1), and is dropped; when
  every case is, the instance is refused, as vacuous. With a numerator known only at the call, the case is kept,
  and the call decides it.
- **Undetermined:** as at L3, before any split. The under-determined part that decides whether to split holds
  the public variables, and the quotients and remainders once they have joined: it is found with the internal
  variables left out of the equations, as `latent` leaves them out, so an equation that reads one reads it as known:
  a split never binds an under-determined part, since a piece only removes edges. With `latent`, sealing comes
  after every split. A case whose rounds leave unknowns unbound with an
  under-determined part, as `[$max, h, 1]` does where `[$lt, h, 1]`, leaves a family of values that its guards and the
  memberships may still pin. L4 doesn't decide that: the contract is beyond profile, needing `propagate`.
- **Beyond profile:** a case left with an under-determined part, as above; or one left with unknowns unbound, no
  under-determined part, and no term to split, as at L3: `monomial`, or worse.
- **Results** name no case. A determinacy condition's `when` holds its case's guards, and is absent when they
  are none, and a failure's `at` a piecewise term.

### L5: Powers

Class F of #3, and constant powers: `$pow`, inverted by exact roots and exact discrete logs.

- **Operators:** `[$pow, b, e]`, the power, with its operand memberships ([`format.md`](format.md)): the exponent `e` is an
  integer, and the base `b` is nonzero where the exponent is negative.
- **Forward:** always, within ℚ.
- **Inversion:** L1's inversion goes through `$pow` too, in L1's round. With the value `v` that the power must take:
  - **a root,** with the unknown in the base and the exponent `k` bound: the base is a `k`-th root of `v`. When
    `k` is negative, it is a `−k`-th root of `1/v`. Where `k` is odd, there is at most one. Where `k` is even, a
    positive `v` has two, `r` and `−r`, and the base's **sign** picks one. It is known when the base is a variable,
    or a sym, whose declared membership excludes the negative numbers (`ge` or `gt` at 0 or above): the root is
    `r`; or excludes the positive numbers (`le` or `lt` at 0 or below): the root is `−r`. So the requirement on
    the exponent is `{domain: int, ne: 0}` where the base's sign is known, and `{domain: int, mod: 2, rem: 1}`
    where it isn't;
  - **a log,** with the unknown in the exponent and the base `c` bound: the exponent is the integer `n` with
    `cⁿ = v`. There is at most one when `c` is positive and not 1, so the requirement on the base is
    `{domain: rat, gt: 0, ne: 1}`.

  Each requirement is decided as L1's are, at the earliest stage at which its value is known: of a constant, a
  failure means that the equation never defines the unknown; of a parameter, it is a determinacy condition, with
  its membership; at a call, it fails as `membership` at the operand, with its value. An unknown that occurs in
  both the base and the exponent occurs twice, and is not inverted.

  Where the requirements hold, a value `v` may still have no root or log. For a positive `k`, a rational has a
  rational `k`-th root only when the absolute values of its numerator and its denominator are `k`-th powers, and
  it is not negative where `k` is even; `1/v` has no value when `v` is 0; and a rational is a power of `c` only
  when it is `cⁿ` for some integer `n`. Then the step fails as `inverse` at the power's term path, with the value
  `v`, and the unknown has no value. Like a requirement, it is checked on the way down, after the requirements at
  its step, and the way stops there.
- **Coefficients** (L2): a power whose exponent is a constant integer is a product of its base with itself, or the
  reciprocal of one, and `[$pow, b, 0]` is 1. Any other power is one symbol, the same for powers written the same way.

  A power whose constant exponent `e` is past the bound's exponent limit in magnitude
  ([`format.md`](format.md), Numbers) is its base when `e` is odd, and its base squared when `e` is even, whatever `e`'s sign, so `[$pow, k, -71]` is `k`: it is
  bounded only where its base is 0, 1 or −1, and there that is its value. Its node still takes its value and meets
  the bound wherever forward evaluation reaches it. So `[$pow, k, 70]` is `k²` in a coefficient, and with `k = 2` the
  node `[$pow, k, 70]` is past the bound, at instantiate. The rule is exact where the power is bounded, not an identity:
  `[$mul, [$pow, k, 35], [$pow, k, 35]]` is `k⁷⁰`, since each factor is within the limit.
- **Reference determination:** as at L4, with L1's rounds of inversion going through `$pow`.

  For example, with `for_some: {h: {domain: int, ge: 1}, n: {domain: int}}` and
  `accepts: {a: [[$pow, h, 2], [$pow, 2, n]]}`, round 0 binds nothing, and the round of inversion binds `h` by `a₀` and `n`
  by `a₁`. `h`'s membership excludes the negative numbers, so `h` is the root at or above 0. Given `[9, 8]`, `h` is
  3 and `n` is 3. Given `[7, 8]`, the invocation is rejected with `inverse` at `accepts.a[0]`, with the
  value 7; given `[9, 6]`, with `inverse` at `accepts.a[1]`, with 6. With `h: {domain: int}`, `h`'s sign
  isn't known, so the exponent 2 fails `{domain: int, mod: 2, rem: 1}`: `a₀` never defines `h`, and the contract
  is beyond profile. With a parameter `k: {domain: int}` for the exponent, it is a determinacy condition at
  `accepts.a[0].$pow[1]`.
- **Undetermined and beyond profile:** as at L4.
- **Results** name no root or log: a failed one is reported at its power.

## Extensions

| Extension | Requires | Adds | Issue |
|----|----|----|----|
| `monomial` | L2 | Simultaneous systems of pure products, quotients and constant powers of unknowns (class D), solved as linear systems over prime valuations. Never mixed with `$add` in one block. | #3 |
| `latent` | L2 | Internal `for_some` variables the rounds leave unbound, below: nodes over them sealed by known values, the non-escape rule, and the existence of their values, decided at compile time for sealed products, shared or not, and for sealed affine nodes whose bounds can't bind or whose lower bounds bind. A public variable still needs L1 or L2 determinacy. | #5 |
| `propagate` | L1 | Interval × congruence (stride-interval) propagation over the parts the accepted shapes do not determine: a sound, incomplete forward and backward sweep. | #6 |
| `symbolic` | L2 | Observed shapes that are themselves expressions: affine unification over ℚ, and Hermite normal form with integrality. | #6 |

**Open:**

- whether `monomial` is worth committing to at all (#3);
- which existence projections `latent` admits beyond these: affine systems over shared internal variables, by
  Hermite normal form; products that share variables with no private one; and sealed affine nodes with an upper
  bound that binds, or coefficients of both signs (#5);
- whether `propagate` needs a relational domain alongside stride-intervals (#6).

### `latent`

An **internal** variable is a `for_some` variable whose `witness` is `internal`, written or by default
([`format.md`](format.md)). Where the rounds don't bind it, only its existence is asserted: a value that satisfies
the contract exists. A **public** variable is exposed in the witness, and must be determined, as at the level (#5).
This extension decides internal variables the rounds leave unbound. Without it, a contract whose rounds, blocks and
splits leave one unbound is beyond profile, needing the level and `latent`, at the first such variable's entry in
`for_some`. That is decided before the under-determined part (L1), as for a contract stuck above its level: sealing
may bind more, so the contract is not `undetermined` at a profile that can't seal. An internal variable the rounds
bind needs no extension.

- **The rounds.** An internal variable is an unknown, as a public one is, and the rounds bind it where they can. An
  internal variable they bind is computed and checked as any other, and never given in a witness.
- **The level comes first.** The rounds, blocks and splits of the level treat an internal variable as any unknown,
  so a contract solved without `latent` is solved the same way with it. Sealing, non-escape and existence apply
  only to the internal variables they leave unbound.
- **Sealing.** In a case whose rounds, blocks and splits bind nothing more, after every split its level performs, a
  node over internal variables may be **sealed**: a sym or a term that reads, among the unknowns not bound, only
  internal variables, and that an equation defining nothing has alone on one side, with no unknown not bound on its
  other side. It is bound by the first such equation in path order, as a variable is bound by an equality rule (L0),
  and the rounds go on. Its value is the other side's, and what reads it reads that value: its definition is not
  evaluated. For example, with `let: {tokens: [$mul, gh, gw]}` and `accepts: {t: [b, tokens]}`, `t₁` seals `tokens`.
- **What follows the rounds.** The under-determined part and beyond profile consider only the public variables and
  the quotients and remainders. Internal variables the rounds leave unbound are left out.
- **Non-escape.** Every equation, check and yielded dim reads an internal variable that the rounds leave unbound only
  through a sealed node, apart from the variable's own membership. One that reads one otherwise exposes a choice of
  its value: the determination is `undetermined`, and its `free` lists these internal variables, with any public
  variables left free.
- **Existence.** Each internal variable left unbound must have a value, given the sealed values. That is decided at
  compile time, as a requirement on each sealed node: a membership at its path, which its value must be in.

  A **sealed product** is a sealed node whose definition is the product of internal variables, each occurring once,
  and each left unbound by the rounds. Its own values are the products of its variables' values:
  - when each variable's membership is `{domain: int, ge: 1}`, every integer at or above 1: the requirement is
    `{domain: int, ge: 1}`;
  - when each is `{domain: int, ge: 1}` or `{domain: rat, gt: 0}`, and one at least is the second, every positive
    rational: the requirement is `{domain: rat, gt: 0}`.

  A membership that sets more, such as an upper limit or a residue, isn't one of these. A variable of a sealed
  product may be read by other sealed nodes, when they are sealed products too, when its membership is
  `{domain: int, ge: 1}`, and when each of those products has a **private** variable, one that no other sealed node
  reads. Each node's requirement is then its own, as above, and holds of all of them at once: with every shared
  variable 1, each node's value is the product of its private variables. So with `a: [$mul, gh, gw]` and
  `c: [$mul, gh, gd]`, all `{domain: int, ge: 1}`, `a` and `c` each require `{domain: int, ge: 1}`. Where a product
  has no private variable, as `c: [$mul, gh, gw, gd]` beside `a: [$mul, gh, gw]` (`c` must be a multiple of `a`), or
  a shared variable is rational, the nodes' values are tied, and no requirement at one path describes them.

  A **sealed affine node** is a sealed node whose definition, through syms, is `a₁·h₁ + … + aₙ·hₙ + b`: internal
  variables `hᵢ`, each occurring once, each left unbound by the rounds, and each read, when a node is sealed, by no
  other sealed node; and constant integers `aᵢ ≠ 0` and `b`. Each variable's membership is `{domain: int}` with at
  most a lower bound, `ge` or `gt`, and an upper bound, `le` or `lt`, and nothing else. A single variable is never
  sealed this way: the equation that would seal `a·h + b` defines `h` (L1), so inversion binds `h`, and `h`'s own
  membership decides its existence. Its existence condition is decided in two cases:
  - **The bounds can't bind:** some variables have neither bound, and the greatest common divisor `g` of their
    coefficients divides every coefficient. Those variables alone reach every value `b + g·k`, whatever values the
    others take, so no bound limits the values: the requirement is `{domain: int}`, with `mod: g, rem: b mod g` when
    `g > 1`. So `[$add, [$mul, 2, p], [$mul, 6, q], 1]`, with `p` unbounded, requires
    `{domain: int, mod: 2, rem: 1}`, whatever `q`'s bounds.
  - **Lower bounds bind:** every coefficient is positive, and every variable has a lower bound and no upper bound.
    With `lᵢ` the least integer that `hᵢ`'s membership holds, `m₀ = b + a₁·l₁ + … + aₙ·lₙ`, and `g` the greatest
    common divisor of the coefficients, the values are `m₀ + g·k`, for each `k` that is a sum of the numbers
    `aᵢ / g`, each taken any number of times, none at all included. Those sums hold every integer from some point
    on, and miss a finite set, the **gaps**. The requirement is `{domain: int, ge: m₀}`, with
    `mod: g, rem: m₀ mod g` when `g > 1`, and with `ne` holding the values `m₀ + g·k` for each gap `k`, in
    increasing order, when there are any. So `[$add, [$mul, 3, h], [$mul, 5, w]]` with `h, w ≥ 1` takes 8, 11, 13,
    14, and every integer from 16 on, and requires `{domain: int, ge: 8, ne: [9, 10, 12, 15]}`. A node with more
    than **64** gaps, as `[$add, [$mul, 13, h], [$mul, 17, w]]`, with 96, isn't decided.

  Every other sealed affine node is beyond profile, such as one with an upper bound that binds, or with
  coefficients of both signs. Every sealed node must be a sealed product or a sealed affine node whose condition is
  decided: otherwise the determination is beyond profile, needing the level and `latent`, at the first sealed node
  in path order that isn't one. An internal variable left unbound that no sealed node reads is read by nothing, by
  non-escape, apart from its own membership, and needs no requirement. Non-escape is decided first.

  The requirement is the sealed node's existence condition. Where its value reads only parameters, it is an implied
  rule, checked at instantiate, and a failure refuses the instance; otherwise it is a call requirement, checked at
  invoke, and fails as `membership` at the sealed node's path, with its value
  ([`stages.md`](stages.md), The complete template).
- **Results** give no internal variable's value. A witness holds only public variables.

For example, `all-features` ([`format.md`](format.md), Examples) has `gh` and `gw` internal, with
`{domain: int, ge: 1}`, and `tokens: [$mul, gh, gw]`, which `t₁` seals. `gh` and `gw` are left unbound, and are read only
through `tokens`, so nothing exposes them. `tokens` is a sealed product, so its existence condition is
`{domain: int, ge: 1}` at `let.tokens`, checked at invoke. With `yields: {z: [gh]}`, `z₀` reads `gh` other
than through `tokens`: the determination is `undetermined`, with `free: [gh]`. `gh` stays internal there only because
its entry says so: a variable named in a dim is public by default.

## Outside every profile

- **Products of unknowns against a ground value**, outside `monomial`: they are forward-evaluable at every level,
  and no level solves them. Where their unknowns outnumber their equations, as in `h * w = 12` alone, they are the
  under-determined part, and the determination is `undetermined`, with them as `free`, at every level that reaches
  them. Where they don't, as in `h * w = 12` with `h / w = 3`, there is no under-determined part, and the solve is
  beyond profile: only `monomial` takes such a system.
- **General polynomial and rational-function solving** (class E): forward evaluation and canonical-form identity
  only. The integer case is undecidable.
- **The non-goals of #1:** user-defined functions, lowering and code generation, and general SMT or CAS solving.

## Conformance

The conformance corpus is [`conformance/`](../conformance/README.md):

- Each valid case states its **level**: a profile that solves it while no profile below it does, or `never`, where
  no profile solves it ([Outside every profile](#outside-every-profile)). It is pinned at its level, and above it
  only where its result changes; a case whose level no implementation reaches is pinned at the profiles below it that
  show how far they get ([`format.md`](format.md#a-cases-level)).
- A runner proves each level its profile reaches, by determining the case at each profile immediately below the
  level, where it must be beyond profile. A level it doesn't reach, or `never`, it checks at its own profile, where
  the case must not be solvable, and reports as checked that far, not proven.
- A runner runs each pinned result at its own profile. It reports each result beyond its implementation's profile as
  skipped, with the reason, and gives the count.
