# The caliper-contracts Conformance Corpus

Conformance cases, each with its expected results. Every implementation of caliper-contracts runs the same cases and
compares its results with the same files, so two implementations agree exactly when both pass, and a new
implementation needs only a runner. The corpus belongs to no one language: this page is all a runner's author needs.

What a case means, and what its result holds, is the spec's: [`format.md`](../spec/format.md) gives the case and the
result, [`levels.md`](../spec/levels.md) the levels and profiles, and [`stages.md`](../spec/stages.md) the stages. The
corpus only pins what they give on these inputs.

## Layout

The corpus is a tree of groups and cases, laid out by [`format.md`](../spec/format.md#the-corpus). A folder with a
`contract.yaml` is a case; any other folder is a group, this one included. The corpus's entries are groups, and
groups nest at most two deep. Each group has an `index.yaml`: its `title`, one line, and its `entries`, the names
of its cases and groups, each once, in a reader's order. Its `README.md`, optional, says what the group is for; a
runner doesn't read it. Groups are for a reader alone: nothing a case means depends on the group it is in.

A README places a case with a link alone on its line, titled `embed`: `[label](case/ "embed")`, or `[](case/ "embed")`
for the case's own label. On GitHub it is a link; on the [docs site](https://zspacelabs.ai/caliper-contracts/), the
case itself, shown whole, and the docs build fails on an embed that names no case. A group's page lists the cases its
README doesn't place after its text.

Each case is a folder named by its contract's `name`, and identified by its path, such as `levels/l0/rounds`:

| Path | Written by | What |
|----|----|----|
| `contract.yaml` | hand | The contract alone, with its `name` (the folder's), `label` and `description`. The description is Markdown, for a reader. |
| `instances.yaml` | hand | The instances' parameter values, where the case has any. |
| `tests/<name>.yaml` | hand, then bless | A test: `name`, `label`, `description`, `instance` and `given` by hand; `resolved`, and `expect` for a new test, by bless. |
| `tests/index.yaml` | hand | Optional: the tests' order, `entries: [name, ...]`. Without it, the names' order. |
| `README.md` | hand | Optional: more about the case, for a reader. A runner doesn't read it. |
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

The groups, in [`index.yaml`](index.yaml)'s order, each with its own `README.md`: [`examples/`](examples/), with tensor
operations in [`examples/tensors/`](examples/tensors/); [`stages/`](stages/), what read, resolve and instantiate keep
and refuse; [`levels/`](levels/), with a group per level, [`levels/l0/`](levels/l0/) to [`levels/l5/`](levels/l5/), each
opening with the spec's example of what its level adds; and [`extensions/`](extensions/), with
[`extensions/latent/`](extensions/latent/).

## Reading YAML

Every file is YAML read by [`format.md`'s rules](../spec/format.md#reading-yaml): the YAML 1.2 core schema, only the
core tags, an integer within ±(2⁵³ − 1), a key written twice refused. A YAML 1.1 reader gets some of them wrong: it
reads `off` as a boolean and `017` as octal. A runner reads the corpus with its implementation's own reader.

## Runners

A runner reads every case under `conformance/`, assembles its case document and its results, and checks them.

- **The corpus is checked first.** Each group has an `index.yaml` that agrees with its entries, and each case's folder
  keeps the form of [`format.md`](../spec/format.md#checking-the-corpus): its required files, names that are their
  folders' and files' names, labels and descriptions that keep the text rules, a `tests/index.yaml` that agrees with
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
  over case ids, their paths: `*` matches any text, `/` included, `?` one character, and `{a,b}` either
  alternative. After a colon, it may name one part of each case: `:normalized`; `:resolved`, with each test's
  `resolved`; `:compiled`, or `:compiled/<label>` for what it shares and one profile's entry; `:tests`, or
  `:tests/<glob>` for the tests whose names match, their claims but not their `resolved`, which is
  `:resolved`'s. A selector that names no case is a usage error, exit status 2. Bless takes the same selectors.
- **`--only KIND`**, repeated, reports only the kinds named.
- **`--format yaml`** writes the differences for an agent: a YAML list, an item each,
  `{case, test, kind, file, at: {profile, path}, expected, got}`, `test` and each part of `at` only where the
  difference has one, with the counts as comments.

```text
$ cabal run caliper -- conformance ../conformance 'levels/l2/cancelled_divisor'
guarantees: diagnostics, pruning, stages
strategies: reference (select first)
levels/l2/cancelled_divisor
  compiled
    compiled.yaml: profiles.L2.determination.cases[0].bindings[0].round (at L2): expected 2, got 1
  outcome
    tests/fits.yaml: expect.witness.w (at L2): expected 2, got 1
1 cases: 0 passed, 1 differ, 0 malformed; 0 groups malformed; 0 profiles skipped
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
to build each CLI first. CASE is a case's folder, such as `conformance/levels/l0/rounds`, which it assembles into the case
document every CLI reads, or a case document. It prints the reference's result in full, and each other implementation's
only where it differs, after dropping the parts that implementation doesn't guarantee. An implementation whose profile
is below the case's is skipped, with the reason. It exits nonzero when any implementation differs.

## Names, Labels and Descriptions

The corpus is the ground of the user guide: a reader walks a group in its `index.yaml`'s order, and each case's page is
built from its names, labels and descriptions. So they are written for that reader, someone learning to write
contracts, in one voice: plain words, the present tense, and no history.

- **A case's name** is a noun phrase in `snake_case` that names what the contract shows: `affine_inverse`,
  `exact_quotient`, `hidden_product`. Not a number, a level, or a word for "test".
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
- **Order** is a walkthrough. A group's `index.yaml` goes from the simplest case to the hardest, each building on the
  ones before. A case's tests go from the common call to its edges, then to its failures; a `tests/index.yaml` gives
  that order where the names' order doesn't.
- **Renaming** a case renames its folder, its contract's `name` and its group's `index.yaml` entry, and every reference
  to it: `git grep` for its path across the repository, which finds a README's embeds and a docs page's
  `case="<path>"`. Then bless its `normalized.yaml`, which holds the name, label and description as read.

## Adding a Case

1. Make the case's folder, `<group>/<name>/`, with its `contract.yaml`: its `name`, the folder's; a one-line `label`;
   and a `description` in Markdown, saying what the case pins. Add `instances.yaml` where the case has instances, and
   a test a file under `tests/`, each with its `name`, `label`, and `instance` and `given` as its invocation needs;
   order them with `tests/index.yaml` where their names' order is not the one to read them in. Every name, tests and
   instances included, follows the spec's name rule ([`format.md`](../spec/format.md), Reserved names): words such
   as `on`, `off`, `yes`, `no`, `if`, `in` and `max` are `reserved_name`, unless the case is about them.
2. Name the case in its group's `index.yaml`; a new group gets its folder, its `index.yaml` and a `README.md`, and an
   entry in its parent's `index.yaml`.
3. Bless it (`bless ../conformance '<group>/<name>'`): bless finds its level, writes it, and pins the case there.
   Name a higher profile to pin where the result changes (`'<group>/<name>:compiled/<label>'`); for a case no profile
   the reference implements solves, write its `level` by hand, a profile's label or `never`, and name the profiles
   below it to pin. Read each file written against the spec. A result that disagrees with the spec is an implementation's bug, or
   the spec's: fix the one that is wrong, and bless again.
4. Run every runner.
