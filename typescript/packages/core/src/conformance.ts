/**
 * The conformance runner's logic (conformance/README.md, Runners), over a corpus given as files in memory, so that
 * it needs no file system. The command line reads the files; this module checks the corpus, runs each result at
 * its own profile, and compares.
 *
 * - **A result runs at its own profile**, for the target config given, and is compared under the guarantees this
 *   implementation makes. A result is the same under every target config, so the corpus passes under each.
 * - **Skips are explicit:** a result whose profile is beyond this implementation's is skipped, with the reason.
 * - **The corpus is checked too:** each result's label must match its profile, every result must have its case,
 *   and every case a result. A corpus that breaks these is malformed, which is a different failure from a wrong
 *   result.
 * - **With `stages`, by stages** (spec/format.md, Running a case by stages): each case's tree is compared with its
 *   `<case>.read.yaml`; the tree loaded from that file is resolved, and compared with `<case>.resolve.yaml`; and
 *   each result runs from the system loaded from that file, or, for an invalid case, gives the problems the stage
 *   files give. A case without its stage files is malformed. The stage files are the same at every level, so they
 *   are checked for every case, whatever its results' profiles. Without `stages`, they are neither read nor
 *   compared.
 *
 * @module
 */
import { compareResults, compareStageData, type Difference, type Guarantees, yamlToData } from "./compare.js";
import { compareText } from "./path.js";
import { type Extension, isExtension, isLevel, type Profile, profileLabel, withinProfile } from "./profile.js";
import { readCase } from "./read.js";
import { resolveCase } from "./resolve.js";
import { invalidResult, type ResultMap, runCase, runResolved } from "./result.js";
import { DEFAULT_TARGET, type TargetConfig, targetLabel } from "./strategy.js";
import { LoadError, loadSystem, resolveStageData } from "./systemfile.js";
import { readStageData } from "./tree.js";
import { isYamlFailure, readYaml, type YNode } from "./yaml.js";

/** A file of the corpus: its path relative to the corpus root, with `/` between directories, and its text. */
export interface CorpusFile {
  /** The path, relative to the corpus root. */
  readonly path: string;
  /** The text. */
  readonly text: string;
}

/** What became of one result file. */
export type ResultReport =
  | { readonly result: string; readonly status: "passed"; readonly label: string }
  | { readonly result: string; readonly status: "failed"; readonly label: string; readonly differences: Difference[] }
  | { readonly result: string; readonly status: "skipped"; readonly label: string; readonly reason: string };

/** What became of one stage file's check. */
export type StageReport =
  | { readonly file: string; readonly status: "passed" }
  | { readonly file: string; readonly status: "failed"; readonly differences: Difference[] };

/** The runner's report on a corpus. */
export interface CorpusReport {
  /** The profile the implementation implements. */
  readonly implemented: Profile;
  /** The guarantees results were compared under. */
  readonly guarantees: Guarantees;
  /** The target config results were run for. */
  readonly target: TargetConfig;
  /** Each result file's report, by path. */
  readonly results: readonly ResultReport[];
  /** Each stage file's report, by path: none without `stages`. */
  readonly stageFiles: readonly StageReport[];
  /** Each way the corpus itself is malformed. */
  readonly malformed: readonly string[];
  /** The counts. */
  readonly counts: {
    readonly passed: number;
    readonly failed: number;
    readonly skipped: number;
    readonly malformed: number;
    /** The stage files whose check passed. */
    readonly stagesPassed: number;
    /** The stage files whose check failed. */
    readonly stagesFailed: number;
  };
}

/** How a case's results run under `stages`: from what its stage files hold, or not at all, and why. */
type Staged = { readonly run: (profile: Profile) => ResultMap } | { readonly error: string };

/** Whether a stage file holds `{outcome: invalid, problems}`, rather than a tree or a system. */
function invalidStage(y: YNode): { at: string; code: string }[] | undefined {
  if (y.kind !== "map") return undefined;
  const outcome = y.entries.find((e) => e.text === "outcome")?.value;
  const problems = y.entries.find((e) => e.text === "problems")?.value;
  if (outcome?.kind !== "str" || outcome.value !== "invalid" || problems?.kind !== "seq") return undefined;
  return problems.items.map((p) => {
    const field = (k: string) => {
      const v = p.kind === "map" ? p.entries.find((e) => e.text === k)?.value : undefined;
      return v?.kind === "str" ? v.value : "";
    };
    return { at: field("at"), code: field("code") };
  });
}

/** Checks a case's stage files, and gives how its results run. */
function checkStages(
  c: CorpusFile,
  files: ReadonlyMap<string, CorpusFile>,
  g: Guarantees,
  stageFiles: StageReport[],
  malformed: string[],
  target: TargetConfig,
): Staged {
  const stem = c.path.slice(0, -".yaml".length);
  const readFile = files.get(`${stem}.read.yaml`);
  const resolveFile = files.get(`${stem}.resolve.yaml`);
  const report = (file: string, differences: Difference[]) =>
    stageFiles.push(differences.length === 0 ? { file, status: "passed" } : { file, status: "failed", differences });

  if (readFile === undefined) {
    malformed.push(`${c.path}: the case has no ${stem}.read.yaml`);
    return { error: "the case has no read stage file" };
  }
  const expectedRead = readYaml(readFile.text);
  if (isYamlFailure(expectedRead)) {
    malformed.push(`${readFile.path}: ${expectedRead.message}`);
    return { error: "its read stage file is not YAML the format reads" };
  }
  report(readFile.path, compareStageData(yamlToData(expectedRead), readStageData(readCase(c.text)), g));

  const readProblems = invalidStage(expectedRead);
  if (readProblems !== undefined) {
    if (resolveFile !== undefined)
      malformed.push(`${resolveFile.path}: read has problems, so there is no resolve stage`);
    return { run: (profile) => invalidResult(readProblems, profile) };
  }
  if (resolveFile === undefined) {
    malformed.push(`${c.path}: the tree is valid, and the case has no ${stem}.resolve.yaml`);
    return { error: "the case has no resolve stage file" };
  }
  const expectedResolve = readYaml(resolveFile.text);
  if (isYamlFailure(expectedResolve)) {
    malformed.push(`${resolveFile.path}: ${expectedResolve.message}`);
    return { error: "its resolve stage file is not YAML the format reads" };
  }
  const tree = readCase(readFile.text);
  if (!tree.ok) {
    const problems = tree.problems.map((p) => `${p.at} ${p.code}`).join(", ");
    const differences = [{ at: "(root)", expected: "a tree", actual: `the tree file doesn't read: ${problems}` }];
    report(resolveFile.path, differences);
  } else {
    report(
      resolveFile.path,
      compareStageData(yamlToData(expectedResolve), resolveStageData(resolveCase(tree.tree)), g),
    );
  }

  try {
    const loaded = loadSystem(expectedResolve);
    if (!loaded.ok) return { run: (profile) => invalidResult(loaded.problems, profile) };
    return { run: (profile) => runResolved(loaded.resolved, profile, target) };
  } catch (e) {
    if (e instanceof LoadError) return { error: `its system file can't be loaded: ${e.message}` };
    throw e;
  }
}

const RESULT_SUFFIX = ".result.yaml";

/** A stage file's suffix, `.read.yaml` or `.resolve.yaml`, or `undefined` for any other file. */
function stageSuffix(path: string): string | undefined {
  return [".read.yaml", ".resolve.yaml"].find((x) => path.endsWith(x));
}

/** Splits `dir/case.LABEL.result.yaml` into the case's path and the label. */
function splitResult(path: string): { casePath: string; label: string } | undefined {
  const stem = path.slice(0, -RESULT_SUFFIX.length);
  const dot = stem.lastIndexOf(".");
  const slash = stem.lastIndexOf("/");
  if (dot <= slash + 1) return undefined;
  return { casePath: `${stem.slice(0, dot)}.yaml`, label: stem.slice(dot + 1) };
}

/** Reads a result file's `profile`, or why it can't. */
function readProfile(text: string): Profile | string {
  const y = readYaml(text);
  if (isYamlFailure(y)) return `it is not YAML the format reads: ${y.message}`;
  if (y.kind !== "map") return "it is not a map";
  const p = y.entries.find((e) => e.text === "profile")?.value;
  if (p?.kind !== "map") return "it has no profile map";
  const level = p.entries.find((e) => e.text === "level")?.value;
  const exts = p.entries.find((e) => e.text === "extensions")?.value;
  if (level?.kind !== "str" || !isLevel(level.value)) return "its profile has no level";
  if (exts?.kind !== "seq") return "its profile has no extensions list";
  const extensions: Extension[] = [];
  for (const e of exts.items) {
    if (e.kind !== "str" || !isExtension(e.value)) return "its profile names an unknown extension";
    extensions.push(e.value);
  }
  return { level: level.value, extensions };
}

/**
 * Runs a corpus: checks its form, runs each result within the implemented profile at its own profile, for a target
 * config, by default the reference strategy alone, and compares under the guarantees.
 *
 * @example
 * ```ts
 * const report = runCorpus(files, { level: "L0", extensions: [] }, { diagnostics: true, pruning: true, stages: true });
 * report.counts; // { passed: 27, failed: 0, skipped: 51, malformed: 0, stagesPassed: 120, stagesFailed: 0 }
 * ```
 */
export function runCorpus(
  files: readonly CorpusFile[],
  implemented: Profile,
  guarantees: Guarantees,
  target: TargetConfig = DEFAULT_TARGET,
): CorpusReport {
  const sorted = [...files].filter((f) => f.path.endsWith(".yaml")).sort((a, b) => compareText(a.path, b.path));
  const byPath = new Map(sorted.map((f) => [f.path, f]));
  const isStageFile = (path: string) => stageSuffix(path) !== undefined;
  const cases = new Map(
    sorted.filter((f) => !f.path.endsWith(RESULT_SUFFIX) && !isStageFile(f.path)).map((f) => [f.path, f]),
  );
  const resultFiles = sorted.filter((f) => f.path.endsWith(RESULT_SUFFIX));
  const malformed: string[] = [];
  const results: ResultReport[] = [];
  const stageFiles: StageReport[] = [];
  const casesWithResults = new Set<string>();

  const staged = new Map<string, Staged>();
  if (guarantees.stages) {
    for (const c of cases.values())
      staged.set(c.path, checkStages(c, byPath, guarantees, stageFiles, malformed, target));
    for (const f of sorted) {
      const suffix = stageSuffix(f.path);
      if (suffix !== undefined && !cases.has(`${f.path.slice(0, -suffix.length)}.yaml`)) {
        malformed.push(`${f.path}: its case is missing`);
      }
    }
  }

  for (const f of resultFiles) {
    const split = splitResult(f.path);
    if (split === undefined) {
      malformed.push(`${f.path}: its name is not <case>.<label>.result.yaml`);
      continue;
    }
    casesWithResults.add(split.casePath);
    const c = cases.get(split.casePath);
    if (c === undefined) {
      malformed.push(`${f.path}: its case ${split.casePath} is missing`);
      continue;
    }
    const profile = readProfile(f.text);
    if (typeof profile === "string") {
      malformed.push(`${f.path}: ${profile}`);
      continue;
    }
    const label = profileLabel(profile);
    if (label !== split.label) {
      malformed.push(`${f.path}: its label ${split.label} doesn't match its profile, ${label}`);
      continue;
    }
    if (!withinProfile(profile, implemented)) {
      const reason = `the profile ${label} is beyond this implementation's, ${profileLabel(implemented)}`;
      results.push({ result: f.path, status: "skipped", label, reason });
      continue;
    }
    const expected = readYaml(f.text);
    if (isYamlFailure(expected)) {
      malformed.push(`${f.path}: ${expected.message}`);
      continue;
    }
    const from = staged.get(c.path);
    let actual: ResultMap;
    if (from === undefined) actual = runCase(c.text, profile, target);
    else if ("run" in from) actual = from.run(profile);
    else {
      const differences = [{ at: "(root)", expected: "a result run by stages", actual: from.error }];
      results.push({ result: f.path, status: "failed", label, differences });
      continue;
    }
    const differences = compareResults(yamlToData(expected), actual, guarantees);
    results.push(
      differences.length === 0
        ? { result: f.path, status: "passed", label }
        : { result: f.path, status: "failed", label, differences },
    );
  }
  for (const path of cases.keys()) {
    if (!casesWithResults.has(path)) malformed.push(`${path}: the case has no result`);
  }

  const count = (s: ResultReport["status"]) => results.filter((r) => r.status === s).length;
  const stageCount = (s: StageReport["status"]) => stageFiles.filter((r) => r.status === s).length;
  return {
    implemented,
    guarantees,
    target,
    results,
    stageFiles,
    malformed,
    counts: {
      passed: count("passed"),
      failed: count("failed"),
      skipped: count("skipped"),
      malformed: malformed.length,
      stagesPassed: stageCount("passed"),
      stagesFailed: stageCount("failed"),
    },
  };
}

/**
 * Writes a corpus report as text: each failed result with its differences, each skipped one with its reason,
 * each malformed part, then the profile, the strategies run and the guarantees compared under, and the counts.
 */
export function formatCorpusReport(r: CorpusReport): string {
  const lines: string[] = [];
  for (const x of r.results) {
    if (x.status === "failed") {
      lines.push(`FAIL ${x.result}`);
      for (const d of x.differences) lines.push(`  at ${d.at}: expected ${d.expected}, got ${d.actual}`);
    } else if (x.status === "skipped") {
      lines.push(`skip ${x.result}: ${x.reason}`);
    } else {
      lines.push(`pass ${x.result}`);
    }
  }
  for (const x of r.stageFiles) {
    if (x.status === "failed") {
      lines.push(`FAIL ${x.file}`);
      for (const d of x.differences) lines.push(`  at ${d.at}: expected ${d.expected}, got ${d.actual}`);
    } else {
      lines.push(`pass ${x.file}`);
    }
  }
  for (const m of r.malformed) lines.push(`MALFORMED ${m}`);
  const g = Object.entries(r.guarantees)
    .filter(([, on]) => on)
    .map(([k]) => k);
  lines.push(
    `profile ${profileLabel(r.implemented)}; strategies ${targetLabel(r.target)}; guarantees compared: ${g.length > 0 ? g.join(", ") : "none (outcomes only)"}`,
  );
  const c = r.counts;
  const stages = r.guarantees.stages
    ? `stage files: ${c.stagesPassed} passed, ${c.stagesFailed} failed`
    : "stage files: not checked, without stages";
  lines.push(`${c.passed} passed, ${c.failed} failed, ${c.skipped} skipped, ${c.malformed} malformed; ${stages}`);
  return `${lines.join("\n")}\n`;
}
