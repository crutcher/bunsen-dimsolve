# bunsen-dimsolve

A research prototype of the solver for **dimension expressions**: the shape contracts of
[bunsen](https://github.com/zspacelabs/bunsen) (`bunsen::contracts`), and the flow description language,
[fdl](https://github.com/zspacelabs/bunsen-fdl-dev).

A contract says which shapes an operation accepts and which it yields. It names its variables (`for_some`) and
writes each dimension as an expression over them. Given the shapes a caller passes, dimsolve finds the variables'
values (the **witness**) and evaluates the yielded shapes. If no values work, it **rejects** the call, and names
the constraint that failed.

```yaml
contract:
  params: {tile: {domain: int, ge: 1}}                          # fixed once per instance
  for_some: {b: {domain: int, ge: 1}, h: {domain: int, ge: 1}}  # solved on each call
  accepts: {x: [b, (* h tile)]}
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
  ([`haskell/`](haskell)), with Rust and TypeScript trials to follow.

One implementation is chosen for bunsen only after that. How the work is done is in [`AGENTS.md`](AGENTS.md),
and the open questions start at [issue #1](https://github.com/crutcher/bunsen-dimsolve/issues/1).

## Status

<!-- status:begin -->
*Updated 2026-12-23 00:00 UTC.*

**What you can write today.** The language grows in levels, each adding to the one before
([`spec/levels.md`](spec/levels.md)). All of these are specified, and the Haskell reference solves them all:

| Level | What it adds | For example |
|----|----|----|
| L0 | A dimension that is a variable on its own, and arithmetic whose variables are already known | `x: [b, c]`, `y: [(* 2 c)]` |
| L1 | Solving one equation for one unknown | `x: [(* h tile)]` gives `h = x₀ / tile` |
| L2 | Solving several linear equations together | `x: [(+ h w), (- h w)]` |
| L3 | Integer division and remainders | `x: [(div n 4), (mod n 4)]` gives `n = 4·x₀ + x₁` |
| L4 | `if`, `abs`, `min` and `max`, by trying each case | `x: [(abs d)]` |
| L5 | Powers, solved by exact roots and logarithms | `x: [(^ h 2), (^ 2 n)]` |

**Latent variables**, an optional extension, are variables whose values a contract never reveals, only that
some exist. For example, a token count `(* gh gw)` from a grid of `gh` by `gw` groups: a call passes the count,
and dimsolve checks that some `gh` and `gw` give it, without choosing them. For now this covers products of
latent variables.

The conformance suite has 50 cases and 62 expected results, and the reference passes them all.

**What's happening now.** Two new implementations, in Rust and TypeScript, are being written from the spec
alone, without looking at the reference. Wherever the spec turns out unclear, it gets fixed. That is how we
learn whether the spec says enough.

**Still open.** Which other kinds of latent variables to support, beyond products. Two further extensions:
solving under bounds (`propagate`) and matching symbolic shapes (`symbolic`). And how an implementation may
choose its own strategy for a solve. Each has an issue under [#1](https://github.com/crutcher/bunsen-dimsolve/issues/1).
<!-- status:end -->

## Trying it

The Haskell reference needs GHC 9.4 and cabal. From `haskell/`:

```sh
cabal run dimsolve -- run CASE.yaml                 # solve a case, and print its result
cabal run dimsolve -- conformance ../conformance    # run the conformance suite
```

## License

MIT.
