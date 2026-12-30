# The caliper-contracts Conformance Corpus

Conformance cases, each next to its expected results. Every implementation of caliper-contracts runs the same cases and
compares its results with the same files, so two implementations agree exactly when both pass, and a new
implementation needs only a runner. The corpus belongs to no one language: this page is all a runner's author needs.

What a case means, and what its result holds, is the spec's: [`format.md`](../spec/format.md) gives the case and the
result, [`levels.md`](../spec/levels.md) the levels and profiles, and [`stages.md`](../spec/stages.md) the stages. The
corpus only pins what they give on these inputs.

## Layout

| Path | What |
|----|----|
| `<topic>/<case>.yaml` | A case: a whole case document ([`format.md`](../spec/format.md)). It starts with a comment saying what it pins. |
| `<topic>/<case>.read.yaml` | Read's output for the case: its tree, in normal form, or read's problems ([`format.md`](../spec/format.md#stage-files)). |
| `<topic>/<case>.resolve.yaml` | Resolve's output for the case: its system, or resolve's problems. Absent when read has problems. |
| `<topic>/<case>.<label>.result.yaml` | An expected result of the case: one for each profile it is pinned at. It starts with a comment naming its case and profile. |

A case's results sit in the same directory as the case. A case may have several: the profile that solves it, and
lower ones whose outcome is `beyond_profile`, which pin how far each level gets.

| Topic | What it pins |
|----|----|
| `examples/` | The spec's examples, which [`format.md`](../spec/format.md#examples) explains: every feature in one case (`all-features`), and a case for each of L0 (`ground`), L1 (`inversion`), L2 (`blocks`), L3 (`divisions`), L4 (`piecewise`) and L5 (`powers`). |
| `docs/` | The examples of the documentation site's Writing Contracts pages, each pinned at the level its page teaches, and at the level that solves it where that differs: what each level solves, what needs a higher level or an extension, and what no level solves. |
| `burn/` | Process signatures of burn's tensor operations, each at a fixed rank, with its options as parameters ([#127](https://github.com/crutcher/bunsen-dimsolve/issues/127)): `matmul` with equal batch dims (`matmul`); `conv2d` with stride, padding, dilation and groups (`conv2d`); `conv_transpose2d` (`conv-transpose2d`); `unfold` on one dim, and its 0-window case rejected (`unfold`); `flatten` (`flatten`); `reshape` with an inferred dim (`reshape`); `narrow` (`narrow`). |
| `read/` | Read's problems, each code at its path (`problems`); a key written twice (`duplicate-key`); integers as YAML 1.2 reads them (`integers`); the reserved words (`reserved`); a contract's name, label and description, kept in the tree and left out of the system (`text`), and the text rules (`text-form`, `text-lines`). |
| `resolve/` | Resolve's problems: names (`names`), memberships (`memberships`), an invocation's given values (`givens`), an instance's own problems, which make it invalid while the case stays valid (`instances`), constant operands outside their operator's membership (`operand-domain`), and a constant term with a partial result past the bound (`partial`). |
| `instantiate/` | The parameter domain, in the order its checks run, and the refusal each gives (`refusals`). |
| `levels/` | What a level cuts: every operator and relation above L0, over values bound, evaluated forward and solved at L0 as at L5 (`forward`); a term above the level over an unknown left unbound, beyond profile at L1 before the under-determined part, and `undetermined` at L4 (`stuck`) |
| `l0/` | L0's reference determination, in rounds (`rounds`); the failures on the boundary, and taint (`boundary`); partial results of a `*` and a `+` past the bound, at instantiate and at the call (`partial`); a membership that excludes several values, an `ne` list (`excluded`). |
| `l1/` | Inversion's requirements by binding time: a determinacy condition, and one that pruning marks, and vacuity (`requirements`); what the accepted shapes never determine (`undetermined`); an instance that leaves only an internal variable free, unsolvable with an empty `free` (`internal`); a requirement checked though another operand has no value (`boundary`); a constant zero factor, and the next equation defining the unknown (`defines`); a quotient zero at the call, and vacuous at instantiate (`quotients`); undetermined before vacuous, and the first vacuous quotient (`conditions`); a quotient that must be a constant 0 (`never`); a division's equation not among the equations below L3 (`division-row`); an inversion's way down through a sum's partial results (`partial-inversion`); a zero quotient over a call-time numerator, not vacuous (`vacuous-numerator`) |
| `l2/` | Exact rank, not structure (`rank`), and free variables that differ from L1's (`free`); a coefficient that cancels (`cancelled`); a repeated unknown, and a divisor of 0 in a coefficient at the call (`repeated`); a product of unknowns, beyond L2 (`product`). Blocks: in later rounds (`chained`), in path order (`order`), reading what occurs, whatever its coefficient (`reads`); a determinant that is a constant (`constant-determinant`); a block condition decided by its determinant's numerator in lowest terms (`stage`, `lowest-terms`, `denominator`), and with rests read at the call (`rests`); a term over constants as its value (`constant-term`); divisors in coefficients over parameters (`divisor`), in terms that cancel (`cancelled-divisor`), and with no value (`zero-divisor`); the bound on a block's values and terms (`bound`); a tainted block (`taint`), and one that an implementation may factor at instantiate (`factored-taint`); powers past the exponent limit in coefficients, over parameters (`power-limit`) and over a value read at the call (`power-call`). |
| `l3/` | A div and mod pair by a parameter, and a remainder out of its range (`pair`); a quotient that is not an integer, and a ceil's division (`ranges`); variables first, with a division bound with its dividend (`forward`); a defining equation checked (`defining`); a block of a variable and its quotient (`block`); a stride family, beyond L3 (`stride`). |
| `l4/` | Piecewise terms over bound values, evaluated forward, and a comparison rule, solved at every level from L0 (`forward`); an abs split, with one case, two and none holding, and a dim failing in the one case taken (`split`); no case taken, and a tie (`guards`); a max and a min whose ties go to the first argument (`ties`); an if over a parameter, with a determinacy condition under its guard (`parameters`); variables first, then the split (`lowest`); a case left under-determined, beyond L4 (`open`); a variable that no case binds (`free`); a block condition with no value at instantiate, under a divisor whose requirement waits for the call (`guarded-block`); a division under an `if`, whose divisor's requirement is checked where forward evaluation reaches it, at instantiate or at the call (`guarded-division`); a case that fails only by its way, undecided, which blocks acceptance though another case holds, with two solutions found at L4 and L5 (`undecided`); and, with no case holding, an undecided case that leaves a variable neither forced nor inadmissible (`undecided-none`); a zero quotient over a zero numerator, undecided (`undecided-zero`); a guard true of constants left out (`constant-guards`), and a split with one piece left, which is none (`one-piece`); a cases failure parting where the taken cases do (`cases-parting`); guards read with later splits' pieces (`later-guards`); free variables as the union over failing cases (`free-union`), with a call-time guard dropping no case (`call-guard-conditions`); vacuity per case (`vacuous-cases`), and none over a call-time numerator (`vacuous-numerator`); and internal variables holding back no split (`internal-split`); and internal variables left out of the equations when deciding a split, so an equation that reads one can match a public variable (`internal-gate`) |
| `l5/` | Roots, with the sign from a variable's or a sym's membership, an odd root, a root of a reciprocal, and values with none (`roots`); logs by bases above and below 1, and a value with none (`logs`); an even root with no known sign, beyond L5 (`unsigned`); a parameter exponent and base, with their determinacy conditions (`parameters`); an exponent and a base bound at the call (`call`); powers in a block's coefficients (`coefficients`). |
| `latent/` | A sealed product, with its existence condition at the call (`sealed`); a sealed term, a rational variable, and a product sealed by a rule (`term`); sealed by a parameter, an implied rule (`parameters`); internal variables the rounds bind, never in a witness, and solved at L1 without `latent` (`bound`); a yield that exposes an internal variable (`escape`); a sum, a sealed affine node with no gaps, and beyond L5 without `latent` (`sum`); a variable two sealed products share, each with a private one (`shared`); products with no private variable, beyond profile (`covered`); affine nodes over one internal variable, bound by inversion, and a sealed affine node whose bounds can't bind, `{int, mod: 2, rem: 1}`, accepted and rejected at the call (`affine`); a sealed affine node whose lower bounds bind, `3h + 5w`, with its gaps in an `ne` list (`frobenius`); one whose coefficients share a factor, with one gap (`semigroup`); one with more than 64 gaps, beyond profile (`gaps`); and a product over a membership not written as one the rule names, undecided (`product-written`) |

**The label** is the result's profile, written as its level, then each of its extensions in the order of
[`levels.md`](../spec/levels.md#extensions), joined by `-`: `L2`, `L5-latent`. A result whose label doesn't match its
`profile` is malformed.

**A result is the reference's.** It holds the reference's outcomes, its reports, and pruning's marks in the complete
template, so one result serves every implementation, whatever it guarantees.

## Reading YAML

Cases and results are YAML read by [`format.md`'s rules](../spec/format.md#reading-yaml): the YAML 1.2 core schema,
only the core tags, an integer within ±(2⁵³ − 1), a key written twice refused. A YAML 1.1 reader gets some of them
wrong: it reads `off` as a boolean and `017` as octal. A runner reads the corpus with its implementation's own reader.

## Runners

A runner finds every case and every result under `conformance/`, and checks each result.

- **A result runs at its own profile.** The runner solves the case at the result's `profile`, and compares the two
  as [`format.md`](../spec/format.md#comparing-results) says: by structure, never by message, and only the parts
  that its implementation guarantees: always the outcomes; the reports with `diagnostics`; pruning's marks with
  `pruning`; the determination's cases with `stages` ([`stages.md`](../spec/stages.md), Outcomes and reports).
  Levels are cumulative, so an implementation can run at any profile up to its own. It gives a lower profile's
  outcomes there, including `beyond_profile`, not its own.
- **With `stages`, by stages.** The runner also checks each case's stage files: it reads the case and compares the
  tree; resolves the tree it loads from `<case>.read.yaml` and compares the system; and runs each result from the
  system it loads from `<case>.resolve.yaml` ([`format.md`](../spec/format.md#stage-files)).
- **Under each strategy.** A runner whose implementation has more than one strategy runs the corpus under each
  one alone, and under all together, with its own target configs: every strategy gives the same outcomes, and the
  same reports where the implementation guarantees `diagnostics` ([`stages.md`](../spec/stages.md), The caller's
  operations). A case names no target config, since a target config is each implementation's own.
- **Skips are explicit.** A result whose profile is beyond the implementation's is skipped, with the reason, and the
  runner gives the count. It is never passed quietly. The runner also says which guarantees it compared under.
- **The corpus is checked too.** Each result's label must match its profile, every result must have its case, and
  every case must have a result, a `<case>.read.yaml`, and, when the tree is valid, a `<case>.resolve.yaml`, and
none when it isn't; every stage file must have its case. A runner
  fails on any of these, and reports it as a malformed corpus, which is a different failure from a wrong result.
- **Bless mode** writes a result, and a case's stage files, from the implementation's: it rewrites each result file
  that differs from what the implementation gives at its profile, and writes a new one when asked for a case at a
  profile. A file that matches is left as it is, comments and all. A change of outcome then shows up as a diff in
  review: read it against the spec, fix whichever is wrong, and run every other runner on the result.

Runners today:

| Language | Profile | Guarantees | Check | Bless |
|----|----|----|----|----|
| Haskell, the reference ([`haskell/`](../haskell)) | `L0` to `L5`, and `L2-latent` to `L5-latent` | `diagnostics`, `pruning`, `stages` | `cabal run caliper -- conformance ../conformance`, from `haskell/`; also a test of `cabal test` | `cabal run caliper -- bless ../conformance`, or `… bless CASE LABEL` for a new result |
| Rust ([`rust/`](../rust)) | `L0` to `L3` | `diagnostics`, `pruning` | `cargo run --bin caliper -- conformance ../conformance`, from `rust/`; also a test of `cargo test` | none |
| TypeScript ([`typescript/`](../typescript)) | `L0` to `L3` | `diagnostics`, `pruning`, `stages` | `pnpm conformance`, from `typescript/`; also a test of `pnpm test` | none |

## Probing

To see how every implementation handles one case, before it is blessed or while a trial's finding is settled, run
`scripts/probe CASE PROFILE` from the repository's root, with `--strategies` and `--select` passed through and
`--build` to build each CLI first. It prints the reference's result in full, and each other implementation's only
where it differs, after dropping the parts that implementation doesn't guarantee. An implementation whose profile is
below the case's is skipped, with the reason. It exits nonzero when any implementation differs.

## Adding a Case

1. Write the case, with its leading comment, in a topic's directory; a new topic gets a row in the table above.
   Every name in it, invocations and instances included, follows the spec's name rule
   ([`format.md`](../spec/format.md), Reserved names): words such as `on`, `off`, `yes`, `no`, `if`, `in` and
   `max` are `reserved_name`, unless the case is about them.
2. Bless it at each profile it pins (`bless CASE PROFILE`), and read each new result against the spec. A result that
   disagrees with the spec is an implementation's bug, or the spec's: fix the one that is wrong, and bless again.
3. Run every runner.
