# Language Levels

> **Status: draft proposal.** This page groups the expression features of
> [#3](https://github.com/crutcher/bunsen-dimsolve/issues/3) and the solver families of
> [#1](https://github.com/crutcher/bunsen-dimsolve/issues/1) into levels that can be implemented one at a time. Each
> open question it depends on is marked, with its issue.

A **level** is a set of operators an implementation reads, plus the inversion rules it applies to them. Levels are
cumulative: L*n* includes everything in L*n−1*. An **extension** is a named capability, outside the series, that
an implementation may add on top of a level it requires.

An implementation's **profile** is its level plus its extensions. For example: `L2 + latent`.

## Principles

- **One meaning.** Forward evaluation is total, apart from an operand outside the membership its operator puts on
  it, such as a divisor of 0 ([`format.md`](format.md), Operand memberships), and the same at every level. An
  expression has the same value in every implementation whose profile admits it. A higher level adds operators
  and solving power. It never changes an answer that a lower level gives.
- **Solvability depends on what is bound, not only on the syntax.** Within a profile, whether an expression can be
  solved depends on what is bound when it is reached (#3). For example, `h * w * c` with `w` and `c` bound is
  solvable at L1. So a level does not classify expressions. It sets which operators may appear, and which
  inversions the solver must perform.
- **Three outcomes, never mixed up.** For a contract and an input, an implementation returns one of:
  - **accepted**: the witness and the evaluated shapes;
  - **rejected**: the input fails a check, and the diagnostic names the origin term;
  - **beyond profile**: the contract needs a level or an extension that the implementation lacks, and it names
    which.

  An unsatisfiable input is *rejected*. A solve the implementation can't perform is *beyond profile*.
- **Static where possible.** At every level, whether a contract is within the profile is decided before any input
  or parameter value is seen, at the *analyze* stage ([`stages.md`](stages.md)).
- **Forward only.** A contract is solved from its parameters and its accepted shapes to its yields, never the
  reverse ([`stages.md`](stages.md), rule 3). Solving means finding the variables from the accepted dims; the
  yields are then evaluated.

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
- **Operators:** integer and rational literals; variable and sym names; `+`, binary and unary `−`, `*`, and exact
  `/`, between any expressions; parentheses.
- **Binding:** a variable is bound only by a **direct read** (an accepted dim whose expression is that variable
  alone, so `b := a₀`), or by an **equality rule** with the variable alone on one side, `(= x e)` or `(= e x)`, whose
  other side reads, directly or through syms, only constants, parameters and variables already bound.
- **Reference determination** ([`stages.md`](stages.md), invoke): which equation defines each variable, chosen in
  rounds:
  - round 0 binds each variable that an accepted dim reads directly, from the first such dim in path order;
  - each later round binds each variable still unbound that an equality rule can bind from the variables bound
    in earlier rounds, from the first such rule in path order.

  Paths are in **path order** when compared as text, by code point, as a result orders `at`
  ([`format.md`](format.md)): `x[10]` comes before `x[2]`, and a shape named `a` before one named `x`, whatever
  the order they are written in.

  An accepted dim or an equality rule that binds no variable is a check. For example, with
  `accepts: {x: [b, b, n]}` and `rules: {wide: (= w (* 2 n))}`, round 0 binds `b := x₀` and `n := x₂`, and round 1
  binds `w` by `wide`. `x₁` is a check: given `x: [2, 3, 5]`, the invocation is rejected, with one failure:
  `equality` at `contract.accepts.x[1]`, with the value `2`.
- **Solving:** none. Every other equation is evaluated forward and becomes a check.
- **Rejections:** a failed membership, including one an operator puts on an operand, or a failed equality. Each
  carries the origin term and the values that reached it.
- **Beyond profile:** an unknown that L0 cannot bind; an operator or a relation of a later level; a latent
  variable, which needs the `latent` extension.

### L1: Triangular inversion

The committed *triangular* family: one unknown per equation.

- **Operators:** as L0.
- **Inversion:** for each operator, by the conditions in #3:
  - `+` and `−`: always;
  - `*`: when every other factor is bound and nonzero;
  - `/`: when the unknown is in the numerator and the divisor is bound, or the unknown is the divisor and the
    numerator is bound and nonzero.

  An unknown that occurs more than once in an equation must normalize to an affine expression in that unknown.
- **Scheduling** (#4): maximum matching on the admissible edges, then the Dulmage–Mendelsohn decomposition, then
  block-lower-triangular order. Every block must be a single equation. Surplus equations become consistency
  checks. Each assignment is followed by its exactness and membership checks.
- **Beyond profile:** a block of more than one equation (needs L2). An under-determined part is an error that
  names the free unknowns, unless an extension takes it.
- **Open:** the reference determination (#4): which equation defines a variable when several could, as when two
  dims could each be solved for it.

### L2: Simultaneous affine systems

The committed *linear Diophantine* family.

- **Operators:** as L0.
- **Inversion:** blocks of several equations that are affine in their unknowns, with bound coefficients:
  - ℚ-valued unknowns are eliminated first, by exact rational elimination;
  - the integer residue is solved by Hermite normal form;
  - congruences induced by integrality are reported (#2).
- **Determinacy:** a determined variable needs a block of full column rank (#5).
- **Parameters:** a coefficient that is a parameter (`tile`) is not known at analysis. A block's numeric rank then
  depends on the parameter's values, and is settled at instantiation, where a singular block leaves the instance
  undetermined ([`stages.md`](stages.md)). A coefficient bound only at call time needs a small runtime solve of the
  block (#4).

### L3: Quasi-affine

Class B of #3: `div`, `mod`, `floor` and `ceil` by bound constants.

- **Operators:** `e div c`, `e mod c`, `floor(e)` and `ceil(e)`, where `c` is bound and `> 0`, with the floored
  convention.
- **Forward:** always.
- **Inversion:**
  - a `div` and `mod` pair observed together (`[x div c, x mod c]`) is a bijection;
  - `x mod c = r` as a side condition is a congruence;
  - a lone `div` or `mod` in an inverted position leaves a stride family, which is under-determined unless something
    else pins it, or `propagate` carries it.
- **Open:** whether B is admitted in inverted positions at all (#3); the sign convention, which floored and
  Euclidean division agree on only for `c > 0` (#3).

### L4: Piecewise quasi-affine

Class C of #3.

- **Operators:** `min`, `max`, `abs`, and `if p then e₁ else e₂`, with its short forms, where `p` compares
  quasi-affine terms.
  Comparisons and `∈` also appear as side conditions.
- **Relations:** `<`, `<=`, `>`, `>=` and `!=`, in rules and as an `if`'s condition. Each is only ever a check:
  `!=` gives no bound and no value, so analysis, bounds and propagation may ignore it.
- **Forward:** always.
- **Inversion:** by case split into L3. Each branch's solution is checked against its guard. If more than one
  branch yields a witness, the variable is not determined.

### L5: Powers

The exponent operators of #3, class F.

- **Operators:**
  - `e ^ k`, with `k` a bound integer;
  - `c ^ e`, with `c` bound and `> 0`, and `e` integral.
- **Forward:** always, within ℚ.
- **Inversion:**
  - `e ^ k` with `k ≠ 0`: by exact k-th root. An even `k` needs a known sign, which dim positions supply;
  - `c ^ e` with `c ≠ 1`: by exact discrete log.

## Extensions

| Extension | Requires | Adds | Issue |
|----|----|----|----|
| `monomial` | L2 | Simultaneous systems of pure products, quotients and constant powers of unknowns (class D), solved as linear systems over prime valuations. Never mixed with `+` in one block. | #3 |
| `latent` | L2 | Latent `for_some` variables: the non-escape check, and compile-time existence projection. A determined variable still needs L1 or L2 determinacy. | #5 |
| `propagate` | L1 | Interval × congruence (stride-interval) propagation over the parts the accepted shapes do not determine: a sound, incomplete forward and backward sweep. | #6 |
| `symbolic` | L2 | Observed shapes that are themselves expressions: affine unification over ℚ, and Hermite normal form with integrality. | #6 |

**Open:**

- whether `monomial` is worth committing to at all (#3);
- which existence projections `latent` admits, since positivity-binding affine systems are hard (#5);
- whether `propagate` needs a relational domain alongside stride-intervals (#6).

## Outside every profile

- **Products of unknowns against a ground value** (`h * w = 12`), outside `monomial`: these are ambiguous by
  nature. They are forward-evaluable at every level, and their solve is always beyond profile.
- **General polynomial and rational-function solving** (class E): forward evaluation and canonical-form identity
  only. The integer case is undecidable.
- **The non-goals of #1:** user-defined functions, lowering and code generation, and general SMT or CAS solving.

## Conformance

- Each conformance case states its profile: a minimum level and the extensions it needs.
- A runner reports each case outside its own profile as skipped, with the reason, and gives the count.
- A case whose expected outcome is *beyond profile* states which profile it was run under. A higher profile may
  accept the same contract.
