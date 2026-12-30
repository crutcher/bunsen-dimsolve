# The caliper-contracts Conformance Corpus

Conformance cases, each with its expected results. Every implementation of caliper-contracts runs the same cases and
compares its results with the same files, so two implementations agree exactly when both pass, and a new
implementation needs only a runner. The corpus belongs to no one language: this page is all a runner's author needs.

What a case means, and what its result holds, is the spec's: [`format.md`](../spec/format.md) gives the case and the
result, [`levels.md`](../spec/levels.md) the levels and profiles, and [`stages.md`](../spec/stages.md) the stages. The
corpus only pins what they give on these inputs.

## Layout

The corpus is a folder of topics, each a folder of cases, laid out by
[`format.md`](../spec/format.md#the-corpus). A topic's `INDEX.md` lists every case in it once, a line each, in
order: `* [name](name/) - label`, with the case's name and its contract's label.

Each case is a folder, `<topic>/<name>/`, named by its contract's `name`:

| Path | Written by | What |
|----|----|----|
| `contract.yaml` | hand | The contract alone, with its `name` (the folder's), `label` and `description`. The description is Markdown, for a reader. |
| `instances.yaml` | hand | The instances' parameter values, where the case has any. |
| `tests/<name>.yaml` | hand, then bless | A test: `name`, `label`, `description`, `instance` and `given` by hand; `resolved`, and `expect` for a new test, by bless. |
| `tests/INDEX.md` | hand | Optional: the tests' order, `* [name](name.yaml) - label`. Without it, the names' order. |
| `normalized.yaml` | bless | Read's output: the contract and instances in normal form, or read's problems. |
| `resolved.yaml` | bless | Resolve's output: the system, or resolve's problems. Absent when read has problems. |
| `compiled.yaml` | bless | The case's level, its outcome and signature, and at each profile it is pinned at, the determination, the template and the instances' outcomes. The level is hand-written: bless writes it for a new case where it can, and keeps it. |

**A case's level** is a profile that solves it while no profile below it does, or `never`, where none does
([`format.md`](../spec/format.md#a-cases-level)). The case is pinned at its level, where the reference reaches it,
and above it only where its result changes; a runner proves the level by determining the case at each profile
immediately below it, where it must be beyond profile. A case whose level no implementation reaches, or `never`, is
pinned at profiles below it, which show how far they get, and a runner checks that its own profile doesn't solve it.
A case's result at each pin is assembled from the files ([`format.md`](../spec/format.md#the-corpus)):
`compiled.yaml`'s parts, and each test's claim there. A case where a call can run at a pin has a test.

**A test's outcome is its claim.** `expect` holds the test's outcome wherever it runs, and `except` a profile where
it differs. Bless writes them for a new test, and rewrites a report in them, but never changes an outcome, a witness
or shapes: that is a change to the behaviour the corpus specifies, made by hand.

**A label** is a profile, written as its level, then each of its extensions in the order of
[`levels.md`](../spec/levels.md#extensions), joined by `-`: `L2`, `L5-latent`. `compiled.yaml`'s profiles are in
profile order: by level, then by extensions, fewer first.

**A result is the reference's.** It holds the reference's outcomes, its reports, and pruning's marks in the complete
template, so one set of files serves every implementation, whatever it guarantees.

The topics:

| Topic | What it pins |
|----|----|
| `examples/` | The spec's examples, which [`format.md`](../spec/format.md#examples) explains: every feature in one case (`all_features`), and a case for each of L0 (`ground`), L1 (`inversion`), L2 (`blocks`), L3 (`divisions`), L4 (`piecewise`) and L5 (`powers`). |
| `docs/` | The examples of the documentation site's Writing Contracts pages: what each level solves, what needs a higher level or an extension, and what no level solves. |
| `burn/` | Process signatures of burn's tensor operations, each at a fixed rank, with its options as parameters: `flatten` (`flatten`); `matmul` with equal batch dims (`matmul`); `narrow`, and a slice that runs past its dim (`narrow`); `reshape` with an inferred dim (`reshape`); `unfold` on one dim, and a dim shorter than a window rejected (`unfold`); `conv2d` with stride, padding, dilation and groups (`conv2d`); `conv_transpose2d` (`conv_transpose2d`). |
| `read/` | What read keeps and what it refuses: a contract's name, label and description, kept for a reader and left out of the solve (`pad`); integers as YAML 1.2 reads them (`integers`); the name rules and the reserved words (`name_rules`); the text rules for a contract's own name, label and description (`long_label`, `control_characters`); a problem in each kind of position (`malformed_positions`) and in each term (`malformed_terms`); a membership's words, and a `let` map with no `domain` (`membership_keys`); a number written past the bound (`numbers_past_bound`); an integer past YAML's limit (`integer_past_limit`); a key written twice (`duplicate_key`). |
| `resolve/` | Resolve's problems: names and relations (`names_and_relations`); memberships (`malformed_memberships`), and residues against a wrong `mod` (`malformed_residues`); an empty `params` with no instances (`empty_params`); an invocation's given values (`malformed_invocations`); an instance's own problems, which make it invalid while the case stays valid (`invalid_instances`); constant divisors of 0 (`zero_divisors`); rules and declared requirements over constants, failing (`failing_constant_checks`) and holding (`passing_constant_checks`); constants past the bound (`constants_past_bound`), and partial results past it (`partial_results`); and the guards on operators' requirements (`requirement_guards`). |
| `instantiate/` | The parameter domain, in the order its checks run, and the refusal each gives (`parameter_domain`); a term over parameters past the bound (`terms_past_bound`). |
| `levels/` | What a level cuts: every operator and relation above L0, over values bound, evaluated forward and solved at L0 as at L5 (`forward_evaluation`); a term above the level over unknowns left unbound, beyond profile at L1 before the under-determined part, and `undetermined` at L4 (`max_of_unknowns`). |
| `l0/` | A membership with values left out (`excluded_values`); operator words as names (`operator_words`); a dim that is checked, and fails as `equality` with its value (`dim_check`); rules that bind in rounds, and the checks left over (`rounds`); the failures a rejection reports, and those it leaves out (`reported_failures`); a constant divisor, which needs no check (`constant_operand`); a value past the bound at the call (`term_past_bound`), and the partial results of a long sum or product (`partial_results`). |
| `l1/` | A factor of 0, which never solves for its unknown (`constant_zero_factor`); unknowns that the sizes never determine (`undetermined_sum`, `division_in_yield`); conditions on an instance, one marked pruned, and a refused instance (`determinacy_conditions`); an unknown in a divisor, whose quotient must not be 0, at the call and at the instance (`unknown_divisor`), a quotient that must be 0 (`constant_zero_quotient`), and one over a numerator known at the call (`vacuous_numerator`); an unsolvable instance before a refused one (`conditions_and_vacuity`); an internal variable (`internal_variable`); a divisor checked though its dividend has no value (`divisor_without_dividend`); a solved value past the bound (`inverse_past_bound`), and partial results on the way to an unknown (`partial_inversion`). |
| `l2/` | Blocks: of one equation (`repeated_unknown`), in later rounds (`chained_blocks`), and in path order (`block_order`). Exact rank (`rank`), and free variables that differ from L1's (`free_by_level`); coefficients that cancel (`cancelled_coefficient`), a term over constants (`constant_term`), and a coefficient of 0, still read (`zero_coefficient_cycle`); a product of unknowns, beyond L2 (`product_of_unknowns`). When a block is singular: never (`constant_determinant`), decided at the instance though written with call-time values (`cancelled_call_term`, `cancelled_call_factor`, `call_time_denominator`, `call_time_rests`). Divisors in coefficients: over a parameter (`parameter_divisor`), in terms that cancel (`cancelled_divisor`), and with no value (`zero_divisor`). A block that reads a failed value (`tainted_block`, `tainted_given_dim`); the bound on a block's values and terms (`block_past_bound`); powers past the exponent limit in coefficients, over parameters (`exponent_limit`) and over a value known at the call (`exponent_limit_call`). |
| `l3/` | A division of a solved variable, computed forward (`known_dividend`); a variable rebuilt from its quotient and remainder (`quotient_and_remainder`); a quotient that must be an integer and a remainder below its divisor, and a ceiling's division (`division_ranges`); two divisions of one variable, the second a check (`two_divisions`); a variable and its quotient solved as a block (`quotient_block`); a quotient alone, which leaves a family of values, beyond L3 (`quotient_alone`); coefficients that are rational functions of the parameters, beyond L3 (`rational_coefficients`). |
| `l4/` | Piecewise terms over solved values, checks at every level from L0 (`forward_evaluation`); an `$abs` split into two cases, with one case, two and none holding (`abs_split`); a `$max` and a `$min` whose ties go to the first argument (`tie_breaking`); inversion before any split (`inversion_before_split`); an `$abs` in a rule, with no case taken (`abs_in_rule`). What L4 can't solve: a variable nothing reads (`unread_variable`), and a case that leaves its variable open (`case_left_open`). Parameters and guards: an `$if` over a parameter (`parameter_guard`); guards that constants decide (`constant_guards`), leaving one piece (`one_piece`); a division under an `$if`, checked where it is reached (`guarded_division`); a block under a guard (`guarded_block`); a guard read at the call (`call_time_guard`); the free variables of an unsolvable instance, over its cases (`free_union`); a case no input satisfies, dropped (`vacuous_cases`), and a zero quotient left to the call (`vacuous_numerator`). Deciding among cases: a case that can't follow its way (`undecided_case`), zero over zero (`undecided_zero_quotient`), and an undecided case when none holds (`undecided_none_holds`); where the cases taken part (`cases_parting`); guards read with later choices (`later_guards`). Internal variables, which hold back no split (`internal_split`) and don't count in deciding one (`internal_gate`). |
| `l5/` | Roots, with the sign from a variable's or a sym's membership (`roots`); a square whose base has no known sign, beyond L5 (`unsigned_square`); logs (`logs`); exponents and bases read at the call (`call_time_powers`) and fixed by parameters (`parameter_powers`); powers as a block's coefficients (`power_coefficients`). |
| `latent/` | An internal variable the shapes solve, with no `latent` needed (`bound_internal`); a sealed product (`sealed_product`), sealed terms in a dim and a rule (`sealed_term`), and a product sealed by a parameter (`sealed_by_parameter`); an internal variable exposed by a yield (`exposed_internal`); two products that share a variable (`shared_variable`), and two with no variable of their own, beyond profile (`no_private_variable`); a product over a membership in an unlisted form, beyond profile (`membership_as_written`); a sealed sum (`sealed_sum`); affine nodes, solved or sealed (`affine_nodes`); a sealed sum bounded below, with gaps (`bounded_below`), with coefficients that share a factor (`shared_factor`), and with too many gaps, beyond profile (`too_many_gaps`). |

## Reading YAML

Every file is YAML read by [`format.md`'s rules](../spec/format.md#reading-yaml): the YAML 1.2 core schema, only the
core tags, an integer within ±(2⁵³ − 1), a key written twice refused. A YAML 1.1 reader gets some of them wrong: it
reads `off` as a boolean and `017` as octal. A runner reads the corpus with its implementation's own reader.

## Runners

A runner reads every case under `conformance/`, assembles its case document and its results, and checks them.

- **The corpus is checked first.** Each topic has an `INDEX.md` that agrees with its cases, and each case's folder
  keeps the form of [`format.md`](../spec/format.md#checking-the-corpus): its required files, names that are their
  folders' and files' names, labels and descriptions that keep the text rules, a `tests/INDEX.md` that agrees with
  the tests, `expect` exactly where a test runs at a pinned profile, `resolved` exactly where the case resolves, and
  `except` only for a pinned profile where the test runs. A contract's `name`, `label` or `description` at which
  `normalized.yaml` holds a problem is the input read refuses, so it is not held to the form; nor is a
  `contract.yaml` that YAML can't read. A folder that breaks the form is a **malformed corpus**, kind `index`, and
  is not compared further.
- **A result runs at its own profile.** At each pinned profile, the runner solves the case and compares the result
  with the one assembled from the files, as [`format.md`](../spec/format.md#comparing-results) says: by structure,
  never by message, and only the parts that its implementation guarantees: always the outcomes; the reports with
  `diagnostics`; pruning's marks with `pruning`; the determination's cases with `stages`
  ([`stages.md`](../spec/stages.md), Outcomes and reports). Levels are cumulative, so an implementation can run at
  any profile up to its own. It gives a lower profile's outcomes there, including `beyond_profile`, not its own. An
  invalid case is pinned at no profile, and runs at any.
- **It proves each level it reaches.** Where a case's level is at or below the runner's own profile, the runner
  determines the case at each profile immediately below the level, and each must be `beyond_profile`. Where it
  isn't, or is `never`, the runner determines the case at its own profile, which must not solve it, and counts the
  level as checked that far, not proven ([`format.md`](../spec/format.md#a-cases-level)).
- **With `stages`, by stages.** The runner reads the case document and compares `normalized.yaml`; resolves the tree
  it loads from `normalized.yaml`, with the tests' invocations, and compares `resolved.yaml` and each test's
  `resolved`; and runs each result from the system it loads from `resolved.yaml`, with each test's `resolved`
  ([`format.md`](../spec/format.md#checking-the-corpus)).
- **Each difference has a kind.** `index`, the corpus's own form; `normalized`, `resolved` and `compiled`, the
  files of those names; `level`, the case's level, proved below it or checked at the runner's own profile;
  `outcome`, a test's outcome, witness and shapes; and `report`, a report wherever it is.
- **Under each strategy.** A runner whose implementation has more than one strategy runs the corpus under each
  one alone, and under all together, with its own target configs: every strategy gives the same outcomes, and the
  same reports where the implementation guarantees `diagnostics` ([`stages.md`](../spec/stages.md), The caller's
  operations). A case names no target config, since a target config is each implementation's own.
- **Skips are explicit.** A pinned profile beyond the implementation's is skipped, with the reason, and the runner
  gives the count. It is never passed quietly. The runner also says which guarantees it compared under.

Runners today:

| Language | Profile | Guarantees | Check | Bless |
|----|----|----|----|----|
| Haskell, the reference ([`haskell/`](../haskell)) | `L0` to `L5`, and `L2-latent` to `L5-latent` | `diagnostics`, `pruning`, `stages` | `cabal run caliper -- conformance ../conformance`, from `haskell/`; also a test of `cabal test` | `cabal run caliper -- bless ../conformance [SEL]...` |
| Rust ([`rust/`](../rust)) | `L0` to `L5`, and `L2-latent` to `L5-latent` | `diagnostics`, `pruning` | `cargo run --bin caliper -- conformance ../conformance [SEL]... [--only KIND]... [--format text\|yaml]`, from `rust/`, with the reference's selectors; also a test of `cargo test` | none |
| TypeScript ([`typescript/`](../typescript)) | `L0` to `L5`, and `L2-latent` to `L5-latent` | `diagnostics`, `pruning`, `stages` | Check only: `pnpm conformance [SEL]... [--only KIND]... [--format text\|yaml]`, from `typescript/`, which runs `caliper conformance ../conformance`; also a test of `pnpm test`, under each strategy | none |

### The reference's check

```sh
cabal run caliper -- conformance ../conformance [SEL]... [--only KIND]... [--format text|yaml]
```

It checks the corpus's form, then every case, and gives each difference grouped by case, then by kind, with its
file, its place in the file, its profile, what the file holds there and what the reference gives; then the counts,
by kind. It exits nonzero on any difference or malformed corpus.

- **Selectors**, after the corpus's directory, narrow the check to the cases and parts they name. A selector is a glob
  over case ids, `<topic>/<name>`: `*` matches any text, `/` included, `?` one character, and `{a,b}` either
  alternative. After a colon, it may name one part of each case: `:normalized`; `:resolved`, with each test's
  `resolved`; `:compiled`, or `:compiled/<label>` for what it shares and one profile's entry; `:tests`, or
  `:tests/<glob>` for the tests whose names match, their claims but not their `resolved`, which is
  `:resolved`'s. A selector that names no case is a usage error, exit status 2. Bless takes the same selectors.
- **`--only KIND`**, repeated, reports only the kinds named.
- **`--format yaml`** writes the differences for an agent: a YAML list, an item each,
  `{case, test, kind, file, at: {profile, path}, expected, got}`, `test` and each part of `at` only where the
  difference has one, with the counts as comments.

```text
$ cabal run caliper -- conformance ../conformance 'l2/cancelled_divisor'
guarantees: diagnostics, pruning, stages
strategies: reference (select first)
l2/cancelled_divisor
  compiled
    compiled.yaml: profiles.L2.determination.cases[0].bindings[0].round (at L2): expected 2, got 1
  outcome
    tests/fits.yaml: expect.witness.w (at L2): expected 2, got 1
1 cases: 0 passed, 1 differ, 0 malformed; 0 topic indexes malformed; 0 profiles skipped
differences: index 0, normalized 0, resolved 0, compiled 1, outcome 1, report 0
```

### Bless

```sh
cabal run caliper -- bless ../conformance [SEL]... [--only KIND]...
```

Bless writes what bless writes, from the reference's outputs for each case document, in the cases and parts the
selectors name, or everywhere: `normalized.yaml`, `resolved.yaml` and `compiled.yaml`; each test's `resolved`; and,
for a test with no `expect`, its `expect`, the outcome at the first pinned profile where it runs, and `except` for
each later profile where the outcome differs. `--only KIND` writes only what differs by the kinds named.

- **It never writes an outcome difference.** A test's outcome, witness or shapes that differs from its claim is
  reported and left. A report in a claim (a rejection's failures, say) is rewritten.
- **It never mends a hand-written file.** A case whose hand-written files break the form is reported and left
  whole. Bless mends only what it writes: a missing or stale stage file, `compiled.yaml`, a test's `resolved`, a new
  test's `expect`.
- **A file that matches is left byte for byte**, comments and all. Where it changes part of a file, it rewrites that
  part and keeps every other line as written: a test's `resolved`, `expect` or `except` block, and not its `label`;
  one profile's entry in `compiled.yaml`, and not the others'.
- **Naming a profile pins it.** `CASE:compiled/<label>` writes that profile's entry, and adds it where the case is not
  yet pinned there. Bless pins a case at its level wherever the reference reaches it: the level written in
  `compiled.yaml`, or, for a new case, the first profile, in profile order, that solves it while none below it does,
  which it writes as the level. A new case no profile solves is pinned at the first profile whose determination is
  not `beyond_profile`, and its level is left for a person to write.

It prints what it wrote, and what it left for a person to settle, and exits nonzero when it left anything. A change
then shows up as a diff in review: read it against the spec, fix whichever is wrong, and run every other runner.

## Probing

To see how every implementation handles one case, before it is blessed or while a trial's finding is settled, run
`scripts/probe CASE PROFILE` from the repository's root, with `--strategies` and `--select` passed through and `--build`
to build each CLI first. CASE is a case's folder, such as `conformance/l0/rounds`, which it assembles into the case
document every CLI reads, or a case document. It prints the reference's result in full, and each other implementation's
only where it differs, after dropping the parts that implementation doesn't guarantee. An implementation whose profile
is below the case's is skipped, with the reason. It exits nonzero when any implementation differs.

## Names, Labels and Descriptions

The corpus is the ground of the user guide: a reader walks a topic in its `INDEX.md`'s order, and each case's page is
built from its names, labels and descriptions. So they are written for that reader, someone learning to write
contracts, in one voice: plain words, the present tense, and no history.

- **A case's name** is a noun phrase in `snake_case` that names what the contract shows: `affine_inverse`,
  `exact_quotient`, `hidden_product`. Not a number, a level (the topic gives it), or a word for "test".
- **A case's label** is its title, at most 80 characters: a phrase in sentence case, with no final period, that says
  what the case shows a reader: "A quotient that must divide exactly". Not a file name, an issue number or a rule's
  internal name.
- **A case's description** is Markdown. Its first paragraph says what the contract says, in words, as a reader of
  the YAML would put it; the next, what the case shows, and why a contract author would care; then, where it helps,
  what its tests try, and what each outcome means. Variables, keys and operators are in backticks: `` `$div` ``,
  `` `for_some` ``. It names no result file, profile file or issue; where a profile matters, it says which and why
  ("from L3, where the quotient's sign is known").
- **A test's name** is a short `snake_case` phrase for the call: `fits`, `too_short`, `zero_divisor`. **Its label**
  says what happens to it, in sentence case: "Accepted: the rows divide evenly", "Rejected: 7 rows don't divide
  by 2", "Not run: the instance fixes a negative stride, and is refused". **Its description**, optional, says why, where the label
  can't.
- **Order** is a walkthrough. A topic's `INDEX.md` goes from the simplest case to the hardest, each building on the
  ones before. A case's tests go from the common call to its edges, then to its failures; a `tests/INDEX.md` gives
  that order where the names' order doesn't.
- **Renaming** a case renames its folder, its contract's `name` and its topic's `INDEX.md` entry, and every reference
  to it: `git grep` for `<topic>/<name>` across the repository, and, in `docs/`, a page's `case="<name>"` and
  `docs/guide.yaml`. Then bless its `normalized.yaml`, which holds the name, label and description as read.

## Adding a Case

1. Make the case's folder, `<topic>/<name>/`, with its `contract.yaml`: its `name`, the folder's; a one-line `label`;
   and a `description` in Markdown, saying what the case pins. Add `instances.yaml` where the case has instances, and
   a test a file under `tests/`, each with its `name`, `label`, and `instance` and `given` as its invocation needs;
   order them with `tests/INDEX.md` where their names' order is not the one to read them in. Every name, tests and
   instances included, follows the spec's name rule ([`format.md`](../spec/format.md), Reserved names): words such
   as `on`, `off`, `yes`, `no`, `if`, `in` and `max` are `reserved_name`, unless the case is about them.
2. List the case in its topic's `INDEX.md`, with its label; a new topic gets its folder, its `INDEX.md`, and a row in
   the table above.
3. Bless it (`bless ../conformance '<topic>/<name>'`): bless finds its level, writes it, and pins the case there.
   Name a higher profile to pin where the result changes (`'<topic>/<name>:compiled/<label>'`); for a case no profile
   the reference implements solves, write its `level` by hand, a profile's label or `never`, and name the profiles
   below it to pin. Read each file written against the spec. A result that disagrees with the spec is an implementation's bug, or
   the spec's: fix the one that is wrong, and bless again.
4. Run every runner.
