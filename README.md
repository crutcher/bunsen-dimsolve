# caliper-contracts

A research prototype of the solver for **dimension expressions**: the shape contracts of
[bunsen](https://github.com/zspacelabs/bunsen) (`bunsen::contracts`), and the flow description language,
[fdl](https://github.com/zspacelabs/bunsen-fdl-dev).

A contract says which shapes an operation accepts and which it yields. It names its variables (`for_some`) and
writes each dimension as an expression over them. Given the shapes a caller passes, caliper-contracts finds the
variables' values (the **witness**) and evaluates the yielded shapes. If no values work, it **rejects** the call, and
names the constraint that failed.

The documentation, with a guide to writing contracts and live examples, is at
[zspacelabs.ai/caliper-contracts](https://zspacelabs.ai/caliper-contracts/).

```yaml
contract:
  params: {tile: {domain: int, ge: 1}}                          # fixed once per instance
  for_some: {b: {domain: int, ge: 1}, h: {domain: int, ge: 1}}  # solved on each call
  accepts: {x: [b, [$mul, h, tile]]}
  yields: {y: [b, h]}
instances: {t8: {tile: 8}}
invocations:
  fits: {instance: t8, shapes: {x: [4, 64]}}
  ragged: {instance: t8, shapes: {x: [4, 60]}}
```

`fits` is accepted, with the witness `{b: 4, h: 8}` and `y: [4, 8]`. `ragged` is rejected: it would need
`h = 15/2`, which isn't an integer.

## What the project makes

The product is a **specification**, not a library:

- [`spec/`](spec): the language, its levels, the stages a solve goes through, and the result format;
- [`conformance/`](conformance): cases, each next to the results it must give, which every implementation runs;
- trial implementations, which show that the spec can be built from its text alone: a Haskell **reference**
  ([`haskell/`](haskell)), and trials in Rust ([`rust/`](rust)) and TypeScript ([`typescript/`](typescript)).

One implementation is chosen for bunsen only after that. How the work is done is in [`AGENTS.md`](AGENTS.md),
and the open questions start at [issue #1](https://github.com/zspacelabs/caliper-contracts/issues/1).

## Status

<!-- status:begin -->
*Updated 2026-12-30 09:45 UTC.*

**What you can write today.** The language grows in levels, each adding to the one before
([`spec/levels.md`](spec/levels.md)). All of these are specified, and all three implementations solve them all:

| Level | What it adds | For example |
|----|----|----|
| L0 | A dimension that is a variable on its own, and arithmetic whose variables are already known | `x: [b, c]`, `y: [[$mul, 2, c]]` |
| L1 | Solving one equation for one unknown | `x: [[$mul, h, tile]]` gives `h = x₀ / tile` |
| L2 | Solving several linear equations together | `x: [[$add, h, w], [$sub, h, w]]` |
| L3 | Integer division and remainders | `x: [[$div, n, 4], [$mod, n, 4]]` gives `n = 4·x₀ + x₁` |
| L4 | `$if`, `$abs`, `$min` and `$max`, by trying each case | `x: [[$abs, d]]` |
| L5 | Powers, solved by exact roots and logarithms | `x: [[$pow, h, 2], [$pow, 2, n]]` |

Each operator is written with a `$` (`$add`, `$mul`, `$lt`), so it never clashes with a name: `max` can be a
variable, and `$max` is the operator. Names are lowercase, with underscores (`h_win`), and avoid the words that
Python or YAML treat specially, so a name can be used as written in either. Every value stays within ±(2⁵³ − 1), the
largest whole number JavaScript holds exactly; a value past that is reported where it arises.

**Latent variables**, an optional extension, are variables whose values a contract never reveals, only that
some exist. For example, a token count `[$mul, gh, gw]` from a grid of `gh` by `gw` groups: a call passes the
count, and caliper-contracts checks that some `gh` and `gw` give it, without choosing them. This covers products of
latent variables, and sums like `2p + 6q + 1`, which can be any odd number, when no limit on the variables gets in
the way.

**Real examples.** Seven tensor operations, such as used in pytorch or burn, are written as contracts, each for one
number of dimensions: matrix multiply, 2-D convolution and its transpose, `unfold`, `flatten`, `reshape` and
`narrow`.

**Three implementations, one answer.** The Haskell reference and the Rust and TypeScript trials, the trials written
from the spec alone, each pass all 151 cases of the conformance suite. Each case says which level it needs, and
every implementation checks that claim: the case must be solvable at that level, and beyond every profile just
below it.

**The docs site** ([zspacelabs.ai/caliper-contracts](https://zspacelabs.ai/caliper-contracts/)) is the conformance
suite itself: a page for each group of cases, with the prose that explains them and the cases shown whole, a page
for each case, and a playground where any case can be edited and solved in the browser.

**What's happening now.** The suite has just been reorganised: by stage, by level and by extension, with each
level's guide to writing contracts moved in beside its cases. The spec's rules for a case's level have a few gaps
the trials found while implementing them, now being settled.

**Still open.**
- Dimensions of unknown number, like `[batch..., n]`, which a `reshape` of any shape needs.
- Empty dimensions, and broadcasting, which tensor libraries use.
- Latent sums whose limits do get in the way, such as `3h + 5w` with both at least 1.
- Three further extensions: solving under bounds (`propagate`), products of unknowns (`monomial`), and matching
  symbolic shapes (`symbolic`).

Each has an issue under [#1](https://github.com/zspacelabs/caliper-contracts/issues/1).
<!-- status:end -->

## Trying it

The Haskell reference needs GHC 9.4 and cabal. From `haskell/`:

```sh
cabal run caliper -- run CASE.yaml                  # solve a case, and print its result
cabal run caliper -- conformance ../conformance     # run the conformance suite
```

## License

MIT.
