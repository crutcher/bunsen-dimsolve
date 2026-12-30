/**
 * The conformance runner (spec/format.md, Checking the corpus; conformance/README.md, Runners), over a corpus given
 * as files in memory. It checks the corpus's own form first (layout.ts), then each case: it assembles the case
 * document and each pinned profile's result from the files, runs this implementation, and compares, by structure,
 * under the guarantees it makes. Each difference is a {@link Finding}, with its kind:
 *
 * | Kind | A difference in |
 * |----|----|
 * | `index` | the corpus's own form: a malformed corpus, not compared further |
 * | `normalized` | `normalized.yaml`, read's output; only under `stages` |
 * | `resolved` | `resolved.yaml`, or a test's `resolved`, resolve's output; only under `stages` |
 * | `compiled` | `compiled.yaml`: the outcome, the signature, each profile's determination, template and instances |
 * | `level` | the case's level, as this implementation proves it: a determination immediately below it that isn't `beyond_profile`, one at this implementation's profile that is `solvable`, or a level it reaches unpinned |
 * | `outcome` | a test's outcome, and an accepted test's witness and shapes |
 * | `report` | a report, wherever it is; only under `diagnostics`, as compare.ts in the core skips it otherwise |
 *
 * **With `stages`, by stages** (spec/format.md, Running a case by stages): the case document is read, and compared
 * with `normalized.yaml`; the tree loaded from `normalized.yaml`, with each test's `instance` and `given`, is
 * resolved, and compared with `resolved.yaml` and each test's `resolved`; and each result is run from the system
 * loaded from `resolved.yaml`, with each test's `resolved`. Without `stages`, the stage files are neither read nor
 * compared, and each result runs from the case document.
 *
 * **Skips are explicit:** a pinned profile beyond this implementation's is skipped, with the reason, and counted.
 *
 * **Each level it reaches is proven** (spec/format.md, A case's level, Proof): where a valid case's level is a profile
 * within this implementation's, the level is pinned, and the case is determined at each profile immediately below it,
 * where it must be `beyond_profile`; the pin at the level is compared as any pin is. Otherwise, where the level is
 * `never` or beyond this implementation's profile, the case is determined at this implementation's own profile, where
 * it must not be `solvable`, and the level is counted as checked up to that profile, not proven. The level's form, and
 * the pins' agreement with it, are the corpus's own (layout.ts).
 *
 * @module
 */
import {
  compareResults,
  compareStageData,
  DEFAULT_TARGET,
  type Difference,
  type Guarantees,
  immediatelyBelow,
  invalidResult,
  LoadError,
  loadSystem,
  type Profile,
  profileLabel,
  type ResultMap,
  readCaseNode,
  readStageData,
  resolveCase,
  resolveStageData,
  runRead,
  runResolved,
  type StageProblem,
  type TargetConfig,
  withinProfile,
  type YNode,
  yamlToData,
} from "@caliper-contracts/core";
import {
  type CaseLevel,
  type CorpusCase,
  type CorpusFile,
  checkGroup,
  corpusCases,
  corpusGroups,
  corpusTree,
  type ExpectedResult,
  expectedResult,
  type IndexIssue,
  loadCase,
  stagedSystem,
  stagedTree,
  testGivens,
} from "./layout.js";
import { coversAnyTest, coversProfile, coversTest, type Selection, type Selector, selectionFor } from "./select.js";

/** The kinds of difference, in the order a report gives them. */
export const KINDS = ["index", "normalized", "resolved", "compiled", "level", "outcome", "report"] as const;

/** A kind of difference. */
export type Kind = (typeof KINDS)[number];

/**
 * Whether a word is a kind of difference.
 *
 * @example
 * ```ts
 * isKind("report"); // true
 * isKind("witness"); // false
 * ```
 */
export function isKind(word: string): word is Kind {
  return (KINDS as readonly string[]).includes(word);
}

/** One difference between the corpus's files and what they must be, or what this implementation gives. */
export interface Finding {
  /** Its kind. */
  readonly kind: Kind;
  /** The file, relative to its case's folder, or its group's. */
  readonly file: string;
  /** Where in the file. */
  readonly place: string;
  /** The profile it was found at, where it was found at one. */
  readonly profile?: string;
  /** The test it is in, where it is in one. */
  readonly test?: string;
  /** What the file holds, or what the form needs. */
  readonly expected: string;
  /** What this implementation gives, or what is there. */
  readonly got: string;
}

/** A pinned profile skipped, and why. */
export interface Skip {
  /** The profile's label. */
  readonly label: string;
  /** Why it was skipped. */
  readonly reason: string;
}

/**
 * How a case's level was settled (spec/format.md, A case's level, Proof): `proven`, below a level this implementation
 * reaches; or `checked`, at this implementation's own profile, for a level that is `never` or beyond it.
 */
export type LevelProof = "proven" | "checked";

/** What became of one case. */
export interface CaseCheck {
  /** The case's id, its path: `levels/l0/rounds`. */
  readonly id: string;
  /** `malformed` where its folder breaks the form; else `differ` where there is a finding, or `passed`. */
  readonly status: "passed" | "differ" | "malformed";
  /** Its findings, in the order found. */
  readonly findings: readonly Finding[];
  /** The pinned profiles skipped. */
  readonly skipped: readonly Skip[];
  /** How its level was settled: `undefined` where it wasn't, for a malformed or invalid case, or one not selected. */
  readonly level: LevelProof | undefined;
}

/** What became of a group's form: its name, its depth, and its `index.yaml`. */
export interface GroupCheck {
  /** The group's id: its path, or `.` for the corpus's own folder. */
  readonly group: string;
  /** Whether the group breaks the form, whatever kinds are reported. */
  readonly malformed: boolean;
  /** Its findings, each kind `index`. */
  readonly findings: readonly Finding[];
}

/** The runner's report on a corpus. */
export interface CorpusCheck {
  /** The profile this implementation implements. */
  readonly implemented: Profile;
  /** The guarantees results were compared under. */
  readonly guarantees: Guarantees;
  /** The target config results were run for. */
  readonly target: TargetConfig;
  /** The kinds reported: every kind, or those `--only` names. */
  readonly kinds: readonly Kind[];
  /** Each group checked: every group, or, under selectors, each that holds a case checked; in the indexes' order. */
  readonly groups: readonly GroupCheck[];
  /** Each case checked, in the indexes' order. */
  readonly cases: readonly CaseCheck[];
  /** The selectors that named no case. */
  readonly unmatched: readonly string[];
}

/** How to run a check. */
export interface CheckOptions {
  /** The profile this implementation implements. */
  readonly implemented: Profile;
  /** The guarantees to compare under. */
  readonly guarantees: Guarantees;
  /** The target config, by default the reference strategy alone. */
  readonly target?: TargetConfig;
  /** The selectors: none checks every case whole. */
  readonly selectors?: readonly Selector[];
  /** The kinds to report: by default, every kind. */
  readonly only?: readonly Kind[];
}

/**
 * A difference's path as a place in a file: keys joined by `.`, each item as `[i]`, after a `prefix`.
 *
 * @example
 * ```ts
 * place(["determination", "cases", "[0]", "round"], ["profiles", "L2"]); // "profiles.L2.determination.cases[0].round"
 * ```
 */
export function place(path: readonly string[], prefix: readonly string[] = []): string {
  let out = "";
  for (const step of [...prefix, ...path]) out += step.startsWith("[") || out === "" ? step : `.${step}`;
  return out === "" ? "(root)" : out;
}

function placeOf(d: Difference, prefix: readonly string[] = []): string {
  return d.keyOrder ? `${place(d.path, prefix)} (key order)` : place(d.path, prefix);
}

function issueFinding(i: IndexIssue): Finding {
  return { kind: "index", file: i.file, place: i.place, expected: i.expected, got: i.got };
}

/** A stage file's difference's kind: `report` for its problems, and otherwise the file's own. */
function stageKind(d: Difference, own: Kind): Kind {
  return d.path[0] === "problems" ? "report" : own;
}

const SHARED = new Set(["profile", "outcome", "problems", "signature"]);
const INSTANCE_REPORT = new Set(["problems", "check", "at", "value", "free"]);
const INVOCATION_REPORT = new Set(["failures", "forced", "inadmissible"]);

/**
 * A result's difference's kind (spec/format.md, Checking the corpus): `report` for a report wherever it is, the
 * problems, a determination's `free`, an instance's report, and a rejection's; `outcome` for the rest of a test's
 * outcome; `compiled` for everything else.
 *
 * @example
 * ```ts
 * resultKind(["invocations", "fits", "witness", "b"]); // "outcome"
 * resultKind(["invocations", "apart", "failures", "[0]", "at"]); // "report"
 * resultKind(["template", "call", "[0]", "pruned"]); // "compiled"
 * ```
 */
export function resultKind(path: readonly string[]): Kind {
  const [top, , key] = path;
  if (top === "problems") return "report";
  if (top === "determination" && path[1] === "free") return "report";
  if (top === "instances" && key !== undefined && INSTANCE_REPORT.has(key)) return "report";
  if (top === "invocations") return key !== undefined && INVOCATION_REPORT.has(key) ? "report" : "outcome";
  return "compiled";
}

/** Where in the files a result's difference is: `compiled.yaml`'s place, or a test's claim. */
function resultFinding(d: Difference, label: string | undefined, expected: ExpectedResult): Finding {
  const kind = resultKind(d.path);
  const base = { kind, expected: d.expected, got: d.actual, ...(label === undefined ? {} : { profile: label }) };
  const [top, name, ...rest] = d.path;
  if (top === "invocations") {
    if (name === undefined) return { ...base, file: "tests/", place: "(every test's claim)" };
    const claim = expected.claims.get(name);
    const file = `tests/${name}.yaml`;
    if (claim === undefined) return { ...base, test: name, file, place: place(rest, ["expect"]) };
    if ("notRun" in claim) return { ...base, test: name, file, place: "(not run: its instance is not instantiated)" };
    return { ...base, test: name, file, place: place(rest, [claim.place]) };
  }
  if (label === undefined || (top !== undefined && SHARED.has(top))) {
    return { ...base, file: "compiled.yaml", place: placeOf(d) };
  }
  return { ...base, file: "compiled.yaml", place: placeOf(d, ["profiles", label]) };
}

/** A stage file's problems, as `{at, code}`. */
function problemsOf(problems: YNode | undefined): StageProblem[] {
  if (problems?.kind !== "seq") return [];
  return problems.items.map((p) => {
    const field = (k: string) => {
      const v = p.kind === "map" ? p.entries.find((e) => e.text === k)?.value : undefined;
      return v?.kind === "str" ? v.value : "";
    };
    return { at: field("at"), code: field("code") };
  });
}

/** A result's data, less a top-level key. */
function without(m: ResultMap, key: string): ResultMap {
  const { [key]: _, ...rest } = m;
  return rest;
}

/**
 * Checks a case's stage files, by stages, and gives how its results run: from `normalized.yaml`'s problems, from
 * `resolved.yaml`'s, or from the system it holds, with the tests' `resolved`; or `undefined` where this
 * implementation can't load it, which is a finding.
 */
function checkStages(
  c: CorpusCase,
  sel: Selection,
  g: Guarantees,
  target: TargetConfig,
  findings: Finding[],
): ((p: Profile) => ResultMap) | undefined {
  // 1. Read the case document, and compare the tree, less its invocations, with normalized.yaml.
  if (sel.normalized) {
    const actual = without(readStageData(readCaseNode(c.document)), "invocations");
    for (const d of compareStageData(yamlToData(c.normalized), actual, g)) {
      findings.push({
        kind: stageKind(d, "normalized"),
        file: "normalized.yaml",
        place: placeOf(d),
        expected: d.expected,
        got: d.actual,
      });
    }
  }
  if (c.readProblems !== undefined) {
    const problems = problemsOf(c.readProblems);
    return (p) => invalidResult(problems, p);
  }

  // 2. Resolve the tree loaded from normalized.yaml, with the tests' invocations, and compare the system.
  if (sel.resolved) {
    const tree = readCaseNode(stagedTree(c, testGivens(c)));
    if (!tree.ok) {
      const got = tree.problems.map((p) => `${p.at} ${p.code}`).join(", ");
      const expected = "a tree that reads, with the tests' invocations";
      findings.push({ kind: "normalized", file: "normalized.yaml", place: "(root)", expected, got });
    } else {
      const actual = resolveStageData(resolveCase(tree.tree));
      const system = actual.system as ResultMap | undefined;
      const invocations = (system?.invocations ?? {}) as ResultMap;
      const file = system === undefined ? actual : { ...actual, system: without(system, "invocations") };
      for (const d of compareStageData(yamlToData(c.resolved as YNode), file, g)) {
        findings.push({
          kind: stageKind(d, "resolved"),
          file: "resolved.yaml",
          place: placeOf(d),
          expected: d.expected,
          got: d.actual,
        });
      }
      for (const t of c.tests) {
        const want = t.resolved === undefined ? undefined : yamlToData(t.resolved);
        const got = invocations[t.name];
        if (want === undefined && got === undefined) continue;
        const ds =
          want === undefined || got === undefined
            ? [
                {
                  at: "",
                  path: [],
                  expected: want === undefined ? "(absent)" : "a resolved invocation",
                  actual: got === undefined ? "(absent)" : "a resolved invocation",
                },
              ]
            : compareStageData(want, got, g);
        for (const d of ds) {
          findings.push({
            kind: "resolved",
            test: t.name,
            file: t.file,
            place: placeOf(d, ["resolved"]),
            expected: d.expected,
            got: d.actual,
          });
        }
      }
    }
  }

  // 3. Load the system from resolved.yaml, with each test's resolved, for each result.
  try {
    const loaded = loadSystem(stagedSystem(c));
    if (!loaded.ok) {
      const problems = loaded.problems;
      return (p) => invalidResult(problems, p);
    }
    return (p) => runResolved(loaded.resolved, p, target);
  } catch (e) {
    if (!(e instanceof LoadError)) throw e;
    const expected = "a system file this implementation loads";
    findings.push({ kind: "resolved", file: "resolved.yaml", place: e.at, expected, got: e.message });
    return undefined;
  }
}

/** A result's determination's outcome, or `none` where it has none. */
function determinationOutcome(r: ResultMap): string {
  const outcome = (r.determination as ResultMap | undefined)?.outcome;
  return typeof outcome === "string" ? outcome : "none";
}

/**
 * Proves a valid case's level as far as `implemented` reaches (spec/format.md, A case's level, Proof), with each
 * failure a finding of kind `level`: `proven` for a level within `implemented`, which must be pinned, and below which,
 * at each profile immediately below it, the case must be `beyond_profile`; `checked` for a level that is `never` or
 * beyond `implemented`, where the case must not be `solvable` at `implemented` itself.
 */
function proveLevel(
  c: CorpusCase,
  level: CaseLevel,
  run: (p: Profile) => ResultMap,
  implemented: Profile,
  findings: Finding[],
): LevelProof {
  const file = "compiled.yaml";
  if (level.kind === "profile" && withinProfile(level.profile, implemented)) {
    if (!c.compiled.profiles.some((p) => p.label === level.label)) {
      const expected = `a pin at the level, ${level.label}, which this implementation reaches`;
      findings.push({ kind: "level", file, place: "level", expected, got: "none" });
    }
    for (const below of immediatelyBelow(level.profile)) {
      const got = determinationOutcome(run(below));
      if (got !== "beyond_profile") {
        const expected = `beyond_profile, immediately below the level, ${level.label}`;
        findings.push({ kind: "level", file, place: "level", profile: profileLabel(below), expected, got });
      }
    }
    return "proven";
  }
  const got = determinationOutcome(run(implemented));
  if (got === "solvable") {
    const label = level.kind === "never" ? "never" : level.label;
    const expected = `a determination that isn't solvable, since the level is ${label}`;
    findings.push({ kind: "level", file, place: "level", profile: profileLabel(implemented), expected, got });
  }
  return "checked";
}

/** Checks one case, its folder's form already checked: its findings, the profiles skipped, and its level's proof. */
function checkCase(
  c: CorpusCase,
  sel: Selection,
  o: Required<Omit<CheckOptions, "only" | "selectors">>,
): { findings: Finding[]; skipped: Skip[]; level: LevelProof | undefined } {
  const findings: Finding[] = [];
  const skipped: Skip[] = [];
  const g = o.guarantees;
  let run: ((p: Profile) => ResultMap) | undefined;
  if (g.stages) run = checkStages(c, sel, g, o.target, findings);
  else {
    const read = readCaseNode(c.document);
    run = (p) => runRead(read, p, o.target);
  }
  if (run === undefined) return { findings, skipped, level: undefined };
  const runAt = run;

  const compare = (profile: Profile, label: string | undefined, keep: (d: Difference) => boolean) => {
    const pinned = c.compiled.profiles.find((p) => p.label === label);
    const expected = expectedResult(c, pinned, profile);
    for (const d of compareResults(expected.result, runAt(profile), g)) {
      if (keep(d)) findings.push(resultFinding(d, label, expected));
    }
  };
  const shared = (d: Difference) => SHARED.has(d.path[0] ?? "");

  // An invalid case is pinned at no profile: its result is the same at every profile, compared at this one's.
  if (c.compiled.outcome === "invalid") {
    if (sel.shared) compare(o.implemented, undefined, () => true);
    return { findings, skipped, level: undefined };
  }
  let sharedDone = !sel.shared;
  for (const p of c.compiled.profiles) {
    const entry = coversProfile(sel, p.label);
    if (!entry && !coversAnyTest(sel) && sharedDone) continue;
    if (!withinProfile(p.profile, o.implemented)) {
      const reason = `the profile ${p.label} is beyond this implementation's, ${profileLabel(o.implemented)}`;
      skipped.push({ label: p.label, reason });
      continue;
    }
    const first = !sharedDone;
    compare(p.profile, p.label, (d) => {
      if (shared(d)) return first;
      const [top, name] = d.path;
      if (top === "invocations") return name === undefined ? coversAnyTest(sel) : coversTest(sel, name);
      return entry;
    });
    sharedDone = true;
  }
  // What the results share, where no pinned profile ran: compared at this implementation's own.
  if (!sharedDone) compare(o.implemented, undefined, shared);
  // The level, from the same results: proven as far as this implementation reaches, or checked at its own profile.
  const level =
    sel.shared && c.compiled.level !== undefined
      ? proveLevel(c, c.compiled.level, runAt, o.implemented, findings)
      : undefined;
  return { findings, skipped, level };
}

/** Whether `path` is `groups` or one of its outer groups. */
function within(path: readonly string[], groups: readonly string[]): boolean {
  return path.length <= groups.length && path.every((p, i) => groups[i] === p);
}

/**
 * Checks a corpus: the form of each group that holds a selected case, every group where there are no selectors, and
 * each selected case's folder's; then each well-formed case, by stages under `stages`, at each pinned profile within
 * the implemented one, for a target config, under the guarantees; and gives every finding, by group and by case, in
 * the indexes' order.
 *
 * @example
 * ```ts
 * const check = checkCorpus(files, { implemented: IMPLEMENTED, guarantees: GUARANTEES });
 * corpusCounts(check); // { cases: 158, passed: 158, differ: 0, malformed: 0, groupsMalformed: 0, … }
 * ```
 */
export function checkCorpus(files: readonly CorpusFile[], options: CheckOptions): CorpusCheck {
  const selectors = options.selectors ?? [];
  const kinds = options.only === undefined || options.only.length === 0 ? [...KINDS] : [...options.only];
  const o = {
    implemented: options.implemented,
    guarantees: options.guarantees,
    target: options.target ?? DEFAULT_TARGET,
  };
  const shown = (f: Finding) => kinds.includes(f.kind);
  const root = corpusTree(files);
  const selected = corpusCases(root).flatMap((folder) => {
    const sel = selectionFor(folder.id, selectors);
    return sel === undefined ? [] : [{ folder, sel }];
  });
  const matched = new Set<string>();
  for (const s of selectors) if (selected.some((x) => s.cases.test(x.folder.id))) matched.add(s.text);

  const groups: GroupCheck[] = corpusGroups(root)
    .filter((g) => selectors.length === 0 || selected.some((x) => within(g.path, x.folder.groups)))
    .map((g) => {
      const issues = checkGroup(g).map(issueFinding);
      return { group: g.id, malformed: issues.length > 0, findings: issues.filter(shown) };
    });
  const cases: CaseCheck[] = selected.map(({ folder, sel }) => {
    const l = loadCase(folder);
    if (l.loaded === undefined) {
      const findings = l.issues.map(issueFinding).filter(shown);
      return { id: folder.id, status: "malformed", findings, skipped: [], level: undefined };
    }
    const r = checkCase(l.loaded, sel, o);
    const findings = r.findings.filter(shown);
    const status = findings.length > 0 ? "differ" : "passed";
    return { id: folder.id, status, findings, skipped: r.skipped, level: r.level };
  });
  const unmatched = selectors.filter((s) => !matched.has(s.text)).map((s) => s.text);
  return { ...o, kinds, groups, cases, unmatched };
}

/** A check's counts. */
export interface CorpusCounts {
  /** The cases checked. */
  readonly cases: number;
  /** The cases with no finding. */
  readonly passed: number;
  /** The well-formed cases with a finding. */
  readonly differ: number;
  /** The malformed cases. */
  readonly malformed: number;
  /** The groups that break the form. */
  readonly groupsMalformed: number;
  /** The pinned profiles skipped. */
  readonly skipped: number;
  /** The levels checked at this implementation's profile, `never` or beyond it, and so not proven. */
  readonly levelsChecked: number;
  /** The findings of each kind. */
  readonly kinds: Readonly<Record<Kind, number>>;
}

/**
 * A check's counts: of cases by status, of malformed groups, of profiles skipped, of levels checked but not proven,
 * and of findings by kind.
 *
 * @example
 * ```ts
 * corpusCounts(check).kinds; // { index: 0, normalized: 0, resolved: 0, compiled: 1, level: 0, outcome: 1, report: 0 }
 * ```
 */
export function corpusCounts(c: CorpusCheck): CorpusCounts {
  const kinds = Object.fromEntries(KINDS.map((k) => [k, 0])) as Record<Kind, number>;
  for (const f of [...c.groups.flatMap((g) => g.findings), ...c.cases.flatMap((x) => x.findings)]) kinds[f.kind]++;
  const status = (s: CaseCheck["status"]) => c.cases.filter((x) => x.status === s).length;
  return {
    cases: c.cases.length,
    passed: status("passed"),
    differ: status("differ"),
    malformed: status("malformed"),
    groupsMalformed: c.groups.filter((g) => g.malformed).length,
    skipped: c.cases.reduce((n, x) => n + x.skipped.length, 0),
    levelsChecked: c.cases.filter((x) => x.level === "checked").length,
    kinds,
  };
}

/**
 * Whether a check passes: no finding of a kind it reports, no malformed case and no malformed group.
 *
 * @example
 * ```ts
 * checkPassed(checkCorpus(loadCorpus("../conformance"), { implemented: IMPLEMENTED, guarantees: GUARANTEES })); // true
 * ```
 */
export function checkPassed(c: CorpusCheck): boolean {
  const n = corpusCounts(c);
  return n.differ === 0 && n.malformed === 0 && n.groupsMalformed === 0;
}
