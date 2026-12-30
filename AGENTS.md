# AGENTS.md

Instructions for coding agents (and people) working in this repository.

## What this is

`caliper-contracts` is a research prototype of the satisfier for the dimension expressions in
[bunsen](https://github.com/zspacelabs/bunsen)'s shape contracts (`bunsen::contracts`), and in the flow
description language, [fdl](https://github.com/zspacelabs/bunsen-fdl-dev). Given a contract's `for_some`
variables, `such_that` definitions and per-dimension expressions, and a set of observed values, it produces the
witness and the evaluated shapes, or a rejection that names the constraint that failed.

The entry point is [issue #1](https://github.com/zspacelabs/caliper-contracts/issues/1). It holds the working
positions, and its sub-issues hold the open questions:

| Issue | Topic |
|----|----|
| [#2](https://github.com/zspacelabs/caliper-contracts/issues/2) | Value domain: exact rationals, integrality as membership |
| [#3](https://github.com/zspacelabs/caliper-contracts/issues/3) | Expression language: operators, classes, restrictions |
| [#4](https://github.com/zspacelabs/caliper-contracts/issues/4) | Scheduling: the forward solve compiled to a straight-line program |
| [#5](https://github.com/zspacelabs/caliper-contracts/issues/5) | Witness determinacy: determined vs latent variables |
| [#6](https://github.com/zspacelabs/caliper-contracts/issues/6) | Under-bound propagation and symbolic matching |
| [#7](https://github.com/zspacelabs/caliper-contracts/issues/7) | Rust building blocks, prior art, test oracles |
| [#23](https://github.com/zspacelabs/caliper-contracts/issues/23) | Solve strategies: plans, each implementation's own, within a target's permitted set |

## Goal: a spec, not just an implementation

This is R&D. The aim is a **minimal specification and an implementation guide**, held in place by a
**conformance suite**, with **trial implementations in Rust, Haskell and TypeScript**. Only after that do we
settle on one implementation for bunsen. So:

- **The spec and the conformance cases are the product.** The implementations exist to test the spec: to show it
  can be built from its text alone, in three languages with different type systems, and to find where it is
  ambiguous, too large or too hard.
- **Meaning flows one way: issue → spec → conformance → implementations.** A change to what an expression means, or
  to what a solve gives, starts as a change to `spec/` with the conformance cases that pin it. Implementations
  follow. If two implementations disagree, one of them or the spec is wrong. Fix the wrong one; never let an
  implementation's behaviour become the definition.
- **Expect to change things.** Code is written to be revised. Prefer a clear structure that is easy to change
  over a clever or fast one. Don't optimize before a conformance case or a benchmark asks for it.
- **Record decisions where they belong.** An open question is settled in its sub-issue, then written into
  `spec/`. Code comments and docs describe what is, not the history of how it got there.

## Layout

| Path | What | Status |
|----|----|----|
| `spec/` | The language-neutral specification: semantics, levels, solver obligations, diagnostics | [`spec/levels.md`](spec/levels.md), [`spec/format.md`](spec/format.md) (the conformance case and result format), [`spec/stages.md`](spec/stages.md) (processing stages) |
| `conformance/` | Shared cases, each next to its expected results, read by every implementation's runner ([`conformance/README.md`](conformance/README.md)) | started |
| `rust/` | Rust trial implementation, built from the spec's text alone ([#87](https://github.com/zspacelabs/caliper-contracts/issues/87)): a cargo workspace, `crates/caliper-contracts` (the core: pure Rust, builds for wasm) and `crates/caliper-contracts-cli` (the `caliper` binary and the conformance runner) | started: `L5` with `latent`, guarantees `diagnostics`, `pruning`; strategies `reference`, `factored`, `fast-reject` |
| `haskell/` | The Haskell **reference** implementation: a cabal project ([#17](https://github.com/zspacelabs/caliper-contracts/issues/17)) | started |
| `typescript/` | TypeScript trial implementation, built from the spec's text alone ([#88](https://github.com/zspacelabs/caliper-contracts/issues/88)): a pnpm workspace, `@caliper-contracts/core` (pure, no Node APIs) and `@caliper-contracts/cli` | started: `L5`, `latent`, guarantees `diagnostics`, `pruning`, `stages`; strategies `reference`, `factored`, `fast-reject` |
| `docs/` | The documentation site, for authors of contracts: the corpus's tree as pages, generated at build time, a page per group showing its README with the cases it embeds, and a page per case; a playground over every case; and a few hand-written pages | started: the landing page, Getting Started, the overview of which contracts solve, Costs and habits, Implementations, the corpus's pages and the playground |

Each tree is created in its own pull request. That PR adds the tree's check commands to [Checks](#checks) below.

## Language levels

The expression language is split into cumulative **levels** (L0 ground evaluation to L5 powers), with optional
**extensions** (`monomial`, `latent`, `propagate`, `symbolic`). They are defined in
[`spec/levels.md`](spec/levels.md). Implementations are built up one level at a time:

- Every conformance case states its minimum level and the extensions it needs.
- A runner states its **profile**: the level and extensions it implements, and the guarantees it makes. It reports each case outside that
  profile as **skipped**, with the reason, and gives the count. It never quietly passes one.
- A solve that needs more than an implementation's profile is **beyond profile**. That is a different outcome from
  a **rejection** of the input. Don't confuse the two in code, in diagnostics or in tests.

## Engineering standards

These apply in every language.

### Types

- **Model the domain in types.** Each stage gets a distinct type: surface expressions, the purified system
  (variables, syms, definitional equations), memberships, schedules (assignments and checks), witnesses,
  and diagnostics. Use enums or sum types for closed sets: operators, membership forms, outcomes, levels. Don't
  use strings, flags or loose maps for them. The caller's objects keep the spec's names: `ProcessTemplate`,
  `ProcessInstance`, `ProcessInvocation` and `ProcessSolution` ([`spec/stages.md`](spec/stages.md)).
- **Make invalid states unrepresentable** where it is cheap. For example: a schedule that cannot refer to an
  unbound node, or a reduced rational that cannot be unreduced. Where it isn't cheap, keep the invariant in one
  constructor, and check it there.
- **Exact arithmetic only.** Values are exact rationals (#2). Never use floating point for a value, a coefficient
  or a bound. Pick integer widths on purpose: use bignums, or fixed width with checked overflow that fails with
  a diagnostic, never wraps.
- **Deterministic output.** Order schedules, witnesses and diagnostics in a specified order, never a hash order, so
  that results reproduce across runs and across implementations.

### Docs

- **Every public item has usage docs**, with a runnable example where it has behaviour: rustdoc doctests in Rust,
  Haddock with examples in Haskell, TSDoc in TypeScript.
- **Module docs** say why the module exists and how its types fit together, with cross-links.
- **Timeless docs.** A doc or comment describes the code as it is, and any contract for how it may change. It never
  narrates a refactor, a fix or a plan. Those go in commit messages and issues.
- **Citations.** The issues' references were cited from memory. Verify one before relying on it in `spec/` or in
  code, and cite what you checked.

### Tests

- **Every module has unit tests**, next to the code, by each language's convention.
- **Property tests for laws.** For example: normalization is idempotent and preserves meaning; a scheduled solve
  agrees with forward evaluation of the witness it gives; the result does not depend on which maximum matching was
  chosen; parsing a printed expression gives back the same expression.
- **Conformance runner.** Each implementation runs the shared `conformance/` suite once it exists.
- **Oracles are dev-only.** Z3 and isl may be used to check results in tests (#7). They are never a runtime
  dependency of a core library.
- **Outcomes are strict; reports are guaranteed or not.** Every implementation gives the same outcomes. Its reports
  (the failures that explain an outcome) are its own, unless it guarantees `diagnostics`, and then they are the
  reference's ([`spec/stages.md`](spec/stages.md), Outcomes and reports). Reports are compared by structure, never by
  message: the failed check, its origin term and the values that reached it. Messages are each implementation's own.

### Dependencies

Keep each core library small and portable. The Rust core stays pure Rust and builds for wasm (no C or C++
bindings). Add a dependency only when it is clearly worth more than the code it saves, and say why in the PR.

## Per-language conventions

These are defaults until the first PR for each tree settles them. That PR updates this section.

- **Rust.** Follow [bunsen-fdl-dev's STYLE.md](https://github.com/zspacelabs/bunsen-fdl-dev/blob/main/STYLE.md),
  adopted from bunsen's, so that a crate drafted here can move into bunsen unchanged: rustdoc on every public item,
  `try_x` / `x` error pairs, `use super::*;` in test modules, and its `rustfmt.toml` (nightly `rustfmt`). Stable
  toolchain, edition 2024; workspace lints deny warnings and warn on missing docs. Values are `Rat`, a reduced
  `num-rational` bignum, never floats. YAML is read from `saphyr-parser`'s events, with the YAML 1.2 core schema,
  the tags, the integer limit and duplicate keys applied by our own code; never a serde-based YAML reader. Laws are
  `proptest` properties; every public item with behaviour has a doctest;
  `crates/caliper-contracts-cli/tests/corpus.rs` runs the corpus.
- **TypeScript.** Follow bunsen-fdl-dev's TypeScript setup: a pnpm workspace, strict `tsc`, Biome for lint and
  format, and vitest. pnpm is pinned by `packageManager` (`pnpm@12.30.1`), with Node ≥ 22.12 (`.node-version`).
  `tsc` is strict, with `noUncheckedIndexedAccess`, `exactOptionalPropertyTypes` and `erasableSyntaxOnly` (no enums
  or parameter properties). Biome's recommended rules, with `noNodejsModules` in `packages/core/src`. Values are
  `Rat`, reduced and on `bigint`; invariants live in private constructors, and closed sets are discriminated unions.
  The core's one runtime dependency is `yaml`, whose node tree our own code reads by the YAML 1.2 core rules. Tests
  sit next to the code as `src/*.test.ts`; laws are fast-check properties, with shared arbitraries in
  `src/testing/`. Each `fc.assert` is awaited in an async test: fast-check 5 reports a failure as a rejected
  promise, which vitest otherwise counts against no test.
- **Haskell** (the reference implementation, [#17](https://github.com/zspacelabs/caliper-contracts/issues/17)):
  - **Toolchain:** GHC 9.4 and cabal, with `GHC2021`, `-Wall` and no warnings left (`-Werror` in CI), formatted by
    fourmolu (`haskell/fourmolu.yaml`).
  - **Tests are QuickCheck properties** wherever a law can be stated, run under `tasty` (`tasty-quickcheck`).
    `tasty-hunit` unit tests pin only fixed examples, such as the spec's own.
    - Give each domain type an `Arbitrary` instance, with `shrink`.
    - Build a law's precondition into its generator (`forAll`), rather than discarding with `==>`.
    - Use `cover` with `checkCoverage` to show that the interesting cases occur.
  - **Doctests:** every Haddock `>>>` example runs as a doctest (`doctest-parallel`).
  - **Types:** `newtype`s and ADTs for the domain types, `Rational` for values, and explicit export lists. A
    constructor whose type has an invariant is not exported.
  - **YAML:** read through `libyaml`'s events, with the YAML 1.2 core rules applied by our own code. Never
    `HsYAML`, which is GPL.

## Checks

Every change passes its tree's checks locally and in CI. Each tree's first PR adds its checks here.

**Haskell**, from `haskell/` (CI: `.github/workflows/haskell.yml`):

```sh
cabal build all --enable-tests --ghc-options=-Werror
cabal test all --test-show-details=direct
cabal run caliper -- conformance ../conformance
cabal haddock --haddock-all
fourmolu --mode check app src test
```

**Rust**, from `rust/` (CI: `.github/workflows/rust.yml`):

```sh
cargo +nightly fmt --check
cargo clippy --workspace --all-targets --all-features
cargo test --workspace
cargo run --bin caliper -- conformance ../conformance
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --workspace
cargo build -p caliper-contracts --target wasm32-unknown-unknown
```

**TypeScript**, from `typescript/` (CI: `.github/workflows/typescript.yml`):

```sh
pnpm install --frozen-lockfile
pnpm check        # biome check
pnpm typecheck    # tsc, strict
pnpm test         # vitest run, the conformance corpus included, under each strategy
pnpm conformance  # build, then caliper conformance ../conformance
```

`pnpm conformance` takes the runner's options after it: selectors (`'levels/l2/*'`, `'levels/l0/rounds:tests'`), `--only KIND`,
`--format yaml`, and `--strategies` and `--select`.

**Docs**, from `docs/` (CI: `.github/workflows/docs.yml`):

```sh
pnpm install --frozen-lockfile
pnpm build        # pnpm typecheck (tsc, strict), pnpm test (vitest), then vitepress build; pnpm dev serves it locally
```

## Workflow

- **Changes land as stacks.** A change of more than one step lands as a stack of small pull requests (the
  `gh stack` extension). Each passes on its own and is built on the one below. Layers are reviewed and merged
  bottom-up.
  - **A layer stays a draft** until its own CI passes, it is mergeable, and nothing above it has to land with it.
    Only then is it marked ready, which tells the maintainer it may be merged. Before reporting a layer ready,
    compare its head on GitHub with the local branch: an amend not pushed is not in the merge.
  - **Before amending a layer below the top,** check every pull request's state in the stack. A layer merged in the
    meantime closes the stack, and further changes go on a new branch off `main`. After the amend, run that
    layer's own checks before pushing, not only the top's
    ([#86](https://github.com/zspacelabs/caliper-contracts/issues/86)).
  - **Before `gh stack rebase`,** commit or set aside every new file, since it stops on untracked files, and check
    that the rebase succeeded before the next step ([#109](https://github.com/zspacelabs/caliper-contracts/issues/109)).
- **A new or changed property law** runs at a high case count, several times, before it is pushed: CI draws a
  fresh random seed on every run, so a law with a gap in its precondition fails there, often on `main`.
- **Commit messages** follow bunsen-fdl-dev's form: `type(scope): summary`, for example
  `feat(levels): …`, `docs(spec): …`, `test(conformance): …`.
- **The README's status.** The Status section of `README.md`, between its `status:begin` and `status:end` markers, is
  a short overview for a reader new to the project: what can be written today, what is being done now, and what
  is open, in plain words, with examples rather than issue numbers and project jargon. Refresh
  it when something it says has changed, with its first line giving the time of the refresh in UTC. Never refresh it
  less than 8 hours after the time it gives: changes in between wait for the next refresh.
- **Link the issue.** A PR names the issue it works on. When a PR settles an open question, it updates the issue,
  as well as `spec/`.

## Balancing the work

A coding agent's work here is of three kinds. The time spent on each is kept near a budget of **10:30:60,
introspection:meta:feature**. The budget binds agents. People choose their own work, and it counts in the audits.

- **Feature** work moves the product: a level or an extension through spec, Haskell and conformance cases, or an
  open question settled in its issue and written into `spec/`.
- **Meta** work lowers the cost of feature work: the conformance runner, generators and shared test helpers,
  oracles, formatting and CI, refactoring that makes the next level cheaper, and process (this file, the agent
  definitions, the progress pages).
- **Introspection** is the analysis of the process: what each kind of work costs, where time is lost, which meta
  work would save the most, and whether past meta work did.

The budget is of time. Pull request counts and lines changed are proxies for it. A layer's time runs from the
previous layer's last commit to its own. Work that ends in no commit, such as an audit, a review, filing issues or
rerunning CI, counts for the time it took. A layer that mixes kinds is split by share.

- **The schedule project.** The GitHub project [Dimsolve schedule](https://github.com/users/crutcher/projects/5)
  holds the order of open work, apart from the issues' sub-issue and blocked-by links. Its order is the one dragged
  in the project, and the maintainer sets it. Each item has a Kind (Feature, Meta or Introspection), a Level where it
  belongs to one, and a Stage (Question, Spec, Haskell, Conformance or Process).
  - Add each new issue, and each new layer's pull request, last in the order, with its Kind, Level and Stage.
  - Set an item's Status to In Progress when work on it starts, and a layer's pull request to In Review when it
    is pushed and marked ready. The project's workflows move merged pull requests and closed issues to Done.
- **Picking the next item.** Before starting a layer, read the last audit. Take the first item in the project's
  order whose blockers are closed. While a kind is under its share, take the first item of that kind instead. Among
  meta items, take the one the last cost-point review ranked highest by time saved.
- **Meta layers land in the open stack**, below the feature layers they help, rather than in stacks of their own.
- **Spills.** A spill is time lost because information wasn't at hand, though it could have been: a formatter round
  from CI, a wrong assumption, a tool's surprise, a check that failed late. Write each at once in the git-ignored
  `scratch/spill/`, as `NNN-slug.md`: its kind, its cost, what was missed, how it was found, and the fix that would
  have prevented it.

Each recurring review posts its result on [#80](https://github.com/zspacelabs/caliper-contracts/issues/80):

| Review | When | What it does |
|----|----|----|
| Audit | when a level's or an extension's stack is merged, and at least daily while work goes on | Classifies the work since the last audit by kind, as the project's Kind field gives it, and by time, against the budget. Files the meta items that would close a shortfall, in the project with Kind Meta. |
| Cost points | with each audit | Ranks the open spills and other measured costs (formatter rounds, failed checks, slow builds) by time lost, and proposes the meta work that removes the largest. Checks that past fixes paid off: a fixed spill's kind doesn't recur. Deletes the spills it handled. |
| Feature order | when a level's or an extension's stack is merged | Reviews the order of the next levels, extensions and trial implementations by what their gaps cost: cases skipped as beyond profile, questions that block a layer, work shaped around a missing piece. A change of order goes to the maintainer. |
