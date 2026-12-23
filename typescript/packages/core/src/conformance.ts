/**
 * The conformance runner's logic (conformance/README.md, Runners), over a corpus given as files in memory, so that
 * it needs no file system. The command line reads the files; this module checks the corpus, runs each result at
 * its own profile, and compares.
 *
 * - **A result runs at its own profile**, and is compared under the guarantees this implementation makes.
 * - **Skips are explicit:** a result whose profile is beyond this implementation's is skipped, with the reason.
 * - **The corpus is checked too:** each result's label must match its profile, every result must have its case,
 *   and every case a result. A corpus that breaks these is malformed, which is a different failure from a wrong
 *   result.
 *
 * @module
 */
import { compareResults, type Difference, type Guarantees, yamlToData } from "./compare.js";
import { compareText } from "./path.js";
import { type Extension, isExtension, isLevel, type Profile, profileLabel, withinProfile } from "./profile.js";
import { runCase } from "./result.js";
import { isYamlFailure, readYaml } from "./yaml.js";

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

/** The runner's report on a corpus. */
export interface CorpusReport {
  /** The profile the implementation implements. */
  readonly implemented: Profile;
  /** The guarantees results were compared under. */
  readonly guarantees: Guarantees;
  /** Each result file's report, by path. */
  readonly results: readonly ResultReport[];
  /** Each way the corpus itself is malformed. */
  readonly malformed: readonly string[];
  /** The counts. */
  readonly counts: {
    readonly passed: number;
    readonly failed: number;
    readonly skipped: number;
    readonly malformed: number;
  };
}

const RESULT_SUFFIX = ".result.yaml";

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
 * Runs a corpus: checks its form, runs each result within the implemented profile at its own profile, and
 * compares under the guarantees.
 *
 * @example
 * ```ts
 * const report = runCorpus(files, { level: "L0", extensions: [] }, { diagnostics: true, pruning: true });
 * report.counts; // { passed: 14, failed: 0, skipped: 58, malformed: 0 }
 * ```
 */
export function runCorpus(files: readonly CorpusFile[], implemented: Profile, guarantees: Guarantees): CorpusReport {
  const sorted = [...files].filter((f) => f.path.endsWith(".yaml")).sort((a, b) => compareText(a.path, b.path));
  // A case's stage files are compared only under `stages`, which this runner doesn't make.
  const isStageFile = (path: string) => path.endsWith(".read.yaml") || path.endsWith(".resolve.yaml");
  const cases = new Map(
    sorted.filter((f) => !f.path.endsWith(RESULT_SUFFIX) && !isStageFile(f.path)).map((f) => [f.path, f]),
  );
  const resultFiles = sorted.filter((f) => f.path.endsWith(RESULT_SUFFIX));
  const malformed: string[] = [];
  const results: ResultReport[] = [];
  const casesWithResults = new Set<string>();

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
    const differences = compareResults(yamlToData(expected), runCase(c.text, profile), guarantees);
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
  return {
    implemented,
    guarantees,
    results,
    malformed,
    counts: {
      passed: count("passed"),
      failed: count("failed"),
      skipped: count("skipped"),
      malformed: malformed.length,
    },
  };
}

/**
 * Writes a corpus report as text: each failed result with its differences, each skipped one with its reason,
 * each malformed part, then the counts and the guarantees compared under.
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
  for (const m of r.malformed) lines.push(`MALFORMED ${m}`);
  const g = Object.entries(r.guarantees)
    .filter(([, on]) => on)
    .map(([k]) => k);
  lines.push(
    `profile ${profileLabel(r.implemented)}; guarantees compared: ${g.length > 0 ? g.join(", ") : "none (outcomes only)"}`,
  );
  const c = r.counts;
  lines.push(`${c.passed} passed, ${c.failed} failed, ${c.skipped} skipped, ${c.malformed} malformed`);
  return `${lines.join("\n")}\n`;
}
