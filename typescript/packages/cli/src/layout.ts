/**
 * The conformance corpus's layout (spec/format.md, The corpus): topics, each a folder of cases, and each case a
 * folder of files, read from a corpus given as files in memory, so that this module needs no file system
 * (corpus.ts reads them from disk).
 *
 * - {@link corpusTopics} sorts the files into {@link TopicFolder}s and {@link CaseFolder}s.
 * - {@link checkTopicIndex} checks a topic's `INDEX.md` against its cases (Checking the corpus).
 * - {@link loadCase} checks a case folder's own form, and gives the {@link CorpusCase} it holds, or each way it
 *   breaks the form: a **malformed corpus**, kind `index`.
 * - {@link assembleDocument} gives the case document from a folder's hand-written files; {@link expectedResult}
 *   a result at a pinned profile, from `compiled.yaml` and each test's claim; {@link stagedTree} and
 *   {@link stagedSystem} the stage files with the tests' invocations put back, for a run by stages.
 *
 * The runner that compares them with what this implementation gives is check.ts.
 *
 * @module
 */
import {
  compareProfiles,
  compareText,
  Description,
  isYamlFailure,
  Label,
  type Profile,
  parseProfileLabel,
  type ResultData,
  type ResultMap,
  readYaml,
  type YamlFailure,
  type YEntry,
  type YNode,
  yamlToData,
} from "@caliper-contracts/core";

/** A file of the corpus: its path relative to the corpus root, with `/` between directories, and its text. */
export interface CorpusFile {
  /** The path, relative to the corpus root. */
  readonly path: string;
  /** The text. */
  readonly text: string;
}

/** A case's folder, `<topic>/<name>/`, with its files. */
export interface CaseFolder {
  /** The topic's folder name. */
  readonly topic: string;
  /** The case's folder name. */
  readonly name: string;
  /** The case's id, `<topic>/<name>`. */
  readonly id: string;
  /** Each file in the folder, by its path within it, `/` between directories: `contract.yaml`, `tests/a.yaml`. */
  readonly files: ReadonlyMap<string, string>;
}

/** A topic's folder, with its `INDEX.md` and its cases. */
export interface TopicFolder {
  /** The topic's folder name. */
  readonly name: string;
  /** The text of its `INDEX.md`, or `undefined` when it has none. */
  readonly index: string | undefined;
  /** Its cases' folders, by name, compared as text by code point. */
  readonly cases: readonly CaseFolder[];
  /** The files in the topic's folder other than `INDEX.md`, which the layout doesn't name. */
  readonly stray: readonly string[];
}

/**
 * One way the corpus breaks its own form: in which file, where in it, what the form needs, and what the file
 * holds. A malformed corpus's difference, kind `index`.
 */
export interface IndexIssue {
  /** The file, relative to its case's folder, or to its topic's for `INDEX.md`. */
  readonly file: string;
  /** Where in the file: a key's path, `line N`, or `(file)` for the file as a whole. */
  readonly place: string;
  /** What the form needs there. */
  readonly expected: string;
  /** What is there. */
  readonly got: string;
}

/**
 * Sorts a corpus's files into topics and cases: each folder at the root is a topic, and each folder in a topic a
 * case. Files at the root, such as `README.md`, are no topic's.
 *
 * @example
 * ```ts
 * corpusTopics([{ path: "l0/INDEX.md", text: "" }, { path: "l0/rounds/contract.yaml", text: "" }]);
 * // [{ name: "l0", index: "", cases: [{ id: "l0/rounds", files: Map { "contract.yaml" => "" }, … }], stray: [] }]
 * ```
 */
export function corpusTopics(files: readonly CorpusFile[]): TopicFolder[] {
  const topics = new Map<
    string,
    { index: string | undefined; cases: Map<string, Map<string, string>>; stray: string[] }
  >();
  for (const f of files) {
    const parts = f.path.split("/");
    const [topic, second] = parts;
    if (parts.length < 2 || topic === undefined || second === undefined) continue;
    let t = topics.get(topic);
    if (t === undefined) {
      t = { index: undefined, cases: new Map(), stray: [] };
      topics.set(topic, t);
    }
    if (parts.length === 2) {
      if (second === "INDEX.md") t.index = f.text;
      else t.stray.push(second);
      continue;
    }
    let c = t.cases.get(second);
    if (c === undefined) {
      c = new Map();
      t.cases.set(second, c);
    }
    c.set(parts.slice(2).join("/"), f.text);
  }
  return [...topics.entries()]
    .sort(([a], [b]) => compareText(a, b))
    .map(([name, t]) => ({
      name,
      index: t.index,
      stray: t.stray.sort(compareText),
      cases: [...t.cases.entries()]
        .sort(([a], [b]) => compareText(a, b))
        .map(([caseName, caseFiles]) => ({ topic: name, name: caseName, id: `${name}/${caseName}`, files: caseFiles })),
    }));
}

// ---------------------------------------------------------------------------------------------------------------
// Index files.

/** One line of an index: the name and the label it gives, and its line number, from 1. */
interface IndexLine {
  readonly name: string;
  readonly label: string;
  readonly line: number;
}

/**
 * Reads an index, a line each, `* [<name>](<name><suffix>) - <label>`, with `suffix` `/` for a topic's cases and
 * `.yaml` for a case's tests: its lines, and each line that breaks the form. An empty line is allowed.
 */
function parseIndex(text: string, file: string, suffix: string): { lines: IndexLine[]; issues: IndexIssue[] } {
  const lines: IndexLine[] = [];
  const issues: IndexIssue[] = [];
  const seen = new Set<string>();
  const form = `* [<name>](<name>${suffix}) - <label>`;
  for (const [i, raw] of text.split("\n").entries()) {
    if (raw === "") continue;
    const place = `line ${i + 1}`;
    // A label may hold a character JavaScript takes for a line's end, such as U+2028: `s` lets `.` match it.
    const m = /^\* \[([^\]]*)\]\(([^)]*)\) - (.*)$/s.exec(raw);
    if (m === null || m[2] !== `${m[1]}${suffix}`) {
      issues.push({ file, place, expected: form, got: raw });
      continue;
    }
    const name = m[1] as string;
    if (seen.has(name)) {
      issues.push({ file, place, expected: `${name} listed once`, got: `${name} listed again` });
      continue;
    }
    seen.add(name);
    lines.push({ name, label: m[3] as string, line: i + 1 });
  }
  return { lines, issues };
}

/**
 * Checks an index against what it lists, both ways: every item is listed, every line names an item, and each line's
 * label is the item's, where `labels` gives one (`undefined` for an item whose label isn't held to the form).
 */
function checkIndex(
  text: string,
  file: string,
  suffix: string,
  labels: ReadonlyMap<string, string | undefined>,
  what: string,
): IndexIssue[] {
  const { lines, issues } = parseIndex(text, file, suffix);
  const listed = new Set(lines.map((l) => l.name));
  for (const l of lines) {
    const place = `line ${l.line}`;
    if (!labels.has(l.name)) {
      issues.push({ file, place, expected: `a line for each ${what}`, got: `${l.name}, which is no ${what}` });
      continue;
    }
    const label = labels.get(l.name);
    if (label !== undefined && label !== l.label) issues.push({ file, place, expected: label, got: l.label });
  }
  for (const name of labels.keys()) {
    if (!listed.has(name)) issues.push({ file, place: "(file)", expected: `a line for ${name}`, got: "none" });
  }
  return issues;
}

/**
 * Checks a topic's `INDEX.md` against its cases (spec/format.md, A topic's folder): it is there; it lists every case
 * once and names no other, each line in the form `* [<name>](<name>/) - <label>`, with the case's contract's label
 * where the case holds one to the form (`labels`, by case name: `undefined` where it doesn't). A file in the topic's
 * folder other than `INDEX.md` is no case's, and breaks the form too.
 *
 * @example
 * ```ts
 * checkTopicIndex(topic, new Map([["rounds", "L0's rounds"]]));
 * // [] when INDEX.md is "* [rounds](rounds/) - L0's rounds\n"
 * ```
 */
export function checkTopicIndex(topic: TopicFolder, labels: ReadonlyMap<string, string | undefined>): IndexIssue[] {
  const stray = topic.stray.map((f) => ({ file: f, place: "(file)", expected: "INDEX.md or a case's folder", got: f }));
  if (topic.index === undefined) {
    return [{ file: "INDEX.md", place: "(file)", expected: "a topic's INDEX.md", got: "none" }, ...stray];
  }
  return [...checkIndex(topic.index, "INDEX.md", "/", labels, "case"), ...stray];
}

// ---------------------------------------------------------------------------------------------------------------
// YAML helpers.

function entry(node: YNode, key: string): YNode | undefined {
  return node.kind === "map" ? node.entries.find((e) => e.text === key)?.value : undefined;
}

function str(key: string, value: YNode): YEntry {
  return { key: { kind: "str", value: key }, text: key, value };
}

function mapNode(entries: readonly YEntry[]): YNode {
  return { kind: "map", entries };
}

function describeNode(n: YNode): string {
  switch (n.kind) {
    case "str":
      return JSON.stringify(n.value);
    case "int":
      return n.value.toString();
    case "float":
      return n.text;
    case "bool":
      return String(n.value);
    case "null":
      return "null";
    case "seq":
      return "a list";
    case "map":
      return "a map";
  }
}

// ---------------------------------------------------------------------------------------------------------------
// The case document.

const TEST_FILE = /^tests\/([^/]+)\.yaml$/;

/**
 * The tests' names, in the tests' order (spec/format.md, A case's folder, Order): `tests/INDEX.md`'s, where it
 * lists exactly the tests, each once; otherwise their names' order, compared as text by code point.
 *
 * @example
 * ```ts
 * testOrder(new Map([["tests/b.yaml", ""], ["tests/a.yaml", ""]])); // ["a", "b"]
 * testOrder(new Map([["tests/b.yaml", ""], ["tests/a.yaml", ""], ["tests/INDEX.md", "* [b](b.yaml) - b\n* [a](a.yaml) - a\n"]]));
 * // ["b", "a"]
 * ```
 */
export function testOrder(files: ReadonlyMap<string, string>): string[] {
  const names = [...files.keys()]
    .map((p) => TEST_FILE.exec(p)?.[1])
    .filter((n): n is string => n !== undefined)
    .sort(compareText);
  const index = files.get("tests/INDEX.md");
  if (index === undefined) return names;
  const { lines } = parseIndex(index, "tests/INDEX.md", ".yaml");
  const listed = lines.map((l) => l.name);
  const same = listed.length === names.length && listed.every((n) => names.includes(n));
  return same ? listed : names;
}

/** A test's invocation, `{instance, shapes}`, from its `instance` and `given`: what it has of them. */
function invocationOf(test: YNode): YNode {
  const instance = entry(test, "instance");
  const given = entry(test, "given");
  return mapNode([
    ...(instance === undefined ? [] : [str("instance", instance)]),
    ...(given === undefined ? [] : [str("shapes", given)]),
  ]);
}

/**
 * The case document of a case's folder (spec/format.md, A case's folder): `contract.yaml`'s value as `contract`,
 * `instances.yaml`'s as `instances` where there is one, and, where there are tests, as `invocations`, an invocation
 * for each test, in the tests' order, from its `instance` and `given`. A file that YAML can't read gives its failure,
 * which read reports as `yaml`, at `$case`: the first, in that order of files.
 *
 * @example
 * ```ts
 * assembleDocument(new Map([["contract.yaml", "for_some: {}"], ["tests/t.yaml", "name: t\ngiven: {x: [1]}"]]));
 * // { kind: "map", entries: [contract: {for_some: {}}, invocations: {t: {shapes: {x: [1]}}}] }
 * ```
 */
export function assembleDocument(files: ReadonlyMap<string, string>): YNode | YamlFailure {
  const read = (path: string): YNode | YamlFailure | undefined => {
    const text = files.get(path);
    return text === undefined ? undefined : readYaml(text);
  };
  const contract = read("contract.yaml") ?? { kind: "null" };
  if (isYamlFailure(contract)) return contract;
  const instances = read("instances.yaml");
  if (instances !== undefined && isYamlFailure(instances)) return instances;
  const invocations: YEntry[] = [];
  for (const name of testOrder(files)) {
    const test = read(`tests/${name}.yaml`) as YNode | YamlFailure;
    if (isYamlFailure(test)) return test;
    invocations.push(str(name, invocationOf(test)));
  }
  return mapNode([
    str("contract", contract),
    ...(instances === undefined ? [] : [str("instances", instances)]),
    ...(invocations.length === 0 ? [] : [str("invocations", mapNode(invocations))]),
  ]);
}

// ---------------------------------------------------------------------------------------------------------------
// A case, loaded.

/** A test of a case: `tests/<name>.yaml`. */
export interface CorpusTest {
  /** The test's name, its file's. */
  readonly name: string;
  /** Its file, within the case's folder. */
  readonly file: string;
  /** `resolved`, where it has one. */
  readonly resolved: YNode | undefined;
  /** `expect`, where it has one. */
  readonly expect: YNode | undefined;
  /** `except`, by profile label, in the order written. */
  readonly except: ReadonlyMap<string, YNode>;
  /** `instance`, as a name, where it has one. */
  readonly instance: string | undefined;
}

/** A profile the case is pinned at: its label, the profile, and its entry in `compiled.yaml`'s `profiles`. */
export interface PinnedProfile {
  /** The label, `L2` or `L5-latent`. */
  readonly label: string;
  /** The profile. */
  readonly profile: Profile;
  /** `{determination, template, instances}`, as `compiled.yaml` holds them. */
  readonly entry: YNode;
}

/** `compiled.yaml`: what the results share, and each pinned profile's own parts. */
export interface Compiled {
  /** `valid` or `invalid`. */
  readonly outcome: "valid" | "invalid";
  /** The case's problems, when it is invalid. */
  readonly problems: YNode | undefined;
  /** The signature, when it is valid. */
  readonly signature: YNode | undefined;
  /** The pinned profiles, in profile order: none when the case is invalid. */
  readonly profiles: readonly PinnedProfile[];
}

/** A case of the corpus, its folder's form checked. */
export interface CorpusCase {
  /** The case's id, `<topic>/<name>`. */
  readonly id: string;
  /** The case document, or the failure of a hand-written file that YAML can't read. */
  readonly document: YNode | YamlFailure;
  /** The tests, in the tests' order. */
  readonly tests: readonly CorpusTest[];
  /** `normalized.yaml`. */
  readonly normalized: YNode;
  /** `normalized.yaml`'s problems, where it holds read's problems rather than a tree. */
  readonly readProblems: YNode | undefined;
  /** `resolved.yaml`, where there is one. */
  readonly resolved: YNode | undefined;
  /** `compiled.yaml`. */
  readonly compiled: Compiled;
}

/** What loading a case's folder gives: the case, or each way the folder breaks the form; and its label for the index. */
export interface LoadedCase {
  /** The case, or `undefined` for a malformed folder. */
  readonly loaded: CorpusCase | undefined;
  /** Each way the folder breaks the form. */
  readonly issues: readonly IndexIssue[];
  /** The contract's label, as the topic's index must give it, or `undefined` where it isn't held to the form. */
  readonly label: string | undefined;
}

const CASE_FILES = new Set([
  "contract.yaml",
  "instances.yaml",
  "normalized.yaml",
  "resolved.yaml",
  "compiled.yaml",
  "tests/INDEX.md",
]);
const TEST_KEYS = ["name", "label", "description", "instance", "given", "resolved", "expect", "except"];
const COMPILED_KEYS = ["outcome", "problems", "signature", "profiles"];
const PROFILE_KEYS = ["determination", "template", "instances"];

/** Whether a stage file holds `{outcome: invalid, problems}`: its problems, or `undefined` for a tree or a system. */
function stageProblems(n: YNode): YNode | undefined {
  const outcome = entry(n, "outcome");
  if (outcome?.kind !== "str" || outcome.value !== "invalid") return undefined;
  return entry(n, "problems") ?? { kind: "seq", items: [] };
}

/** The `at` of each problem a stage file's problems list holds. */
function problemPaths(problems: YNode | undefined): Set<string> {
  const out = new Set<string>();
  if (problems?.kind !== "seq") return out;
  for (const p of problems.items) {
    const at = entry(p, "at");
    if (at?.kind === "str") out.add(at.value);
  }
  return out;
}

/** Checks a text key, `label` or `description`, by the text rules: an issue, or none. */
function textIssue(
  file: string,
  place: string,
  value: YNode | undefined,
  required: boolean,
  rule: (t: string) => unknown,
): IndexIssue | undefined {
  if (value === undefined) {
    return required ? { file, place, expected: `a ${place}`, got: "none" } : undefined;
  }
  if (value.kind !== "str") return { file, place, expected: "a string", got: describeNode(value) };
  const parsed = rule(value.value);
  if (parsed instanceof Label || parsed instanceof Description) return undefined;
  return { file, place, expected: "text by the text rules", got: (parsed as { fault: string }).fault };
}

/** Checks a `name` key: it is there, and is the folder's or the file's name. */
function nameIssue(file: string, value: YNode | undefined, name: string): IndexIssue | undefined {
  if (value?.kind === "str" && value.value === name) return undefined;
  return {
    file,
    place: "name",
    expected: JSON.stringify(name),
    got: value === undefined ? "none" : describeNode(value),
  };
}

/** Reads `compiled.yaml`'s form: what it holds, or `undefined`, with each issue pushed. */
function readCompiled(node: YNode, issues: IndexIssue[]): Compiled | undefined {
  const file = "compiled.yaml";
  const n = issues.length;
  if (node.kind !== "map") {
    issues.push({ file, place: "(file)", expected: "a map", got: describeNode(node) });
    return undefined;
  }
  for (const e of node.entries) {
    if (!COMPILED_KEYS.includes(e.text)) issues.push({ file, place: e.text, expected: "no such key", got: e.text });
  }
  const outcome = entry(node, "outcome");
  if (outcome?.kind !== "str" || (outcome.value !== "valid" && outcome.value !== "invalid")) {
    const got = outcome === undefined ? "none" : describeNode(outcome);
    issues.push({ file, place: "outcome", expected: "valid or invalid", got });
    return undefined;
  }
  const valid = outcome.value === "valid";
  const present = (key: string, wanted: boolean) => {
    if ((entry(node, key) !== undefined) !== wanted) {
      const expected = wanted
        ? `${key}, since the case is ${outcome.value}`
        : `no ${key}, since the case is ${outcome.value}`;
      issues.push({ file, place: key, expected, got: wanted ? "none" : key });
    }
  };
  present("problems", !valid);
  present("signature", valid);
  present("profiles", valid);
  const profiles: PinnedProfile[] = [];
  const pmap = entry(node, "profiles");
  if (pmap !== undefined && pmap.kind !== "map") {
    issues.push({ file, place: "profiles", expected: "a map", got: describeNode(pmap) });
  } else if (pmap !== undefined) {
    for (const e of pmap.entries) {
      const place = `profiles.${e.text}`;
      const profile = parseProfileLabel(e.text);
      if (profile === undefined) {
        issues.push({ file, place, expected: "a profile's label", got: e.text });
        continue;
      }
      if (e.value.kind !== "map") {
        issues.push({ file, place, expected: "a map", got: describeNode(e.value) });
        continue;
      }
      for (const k of e.value.entries) {
        if (!PROFILE_KEYS.includes(k.text)) {
          issues.push({ file, place: `${place}.${k.text}`, expected: "no such key", got: k.text });
        }
      }
      const last = profiles[profiles.length - 1];
      if (last !== undefined && compareProfiles(last.profile, profile) >= 0) {
        issues.push({ file, place, expected: `profiles in profile order, after ${last.label}`, got: e.text });
      }
      profiles.push({ label: e.text, profile, entry: e.value });
    }
  }
  if (issues.length > n) return undefined;
  return { outcome: outcome.value, problems: entry(node, "problems"), signature: entry(node, "signature"), profiles };
}

/**
 * Whether a test runs at a pinned profile (spec/format.md, A case's folder): the determination there is `solvable`,
 * and the test's instance is `instantiated`, or it has none.
 *
 * @example
 * ```ts
 * runsAt(c.compiled.profiles[1], "base"); // true: L1 solves it, and base is instantiated
 * runsAt(c.compiled.profiles[1], "zero"); // false: zero is refused
 * ```
 */
export function runsAt(pinned: PinnedProfile, instance: string | undefined): boolean {
  const outcome = entry(entry(pinned.entry, "determination") ?? { kind: "null" }, "outcome");
  if (outcome?.kind !== "str" || outcome.value !== "solvable") return false;
  if (instance === undefined) return true;
  const i = entry(entry(entry(pinned.entry, "instances") ?? { kind: "null" }, instance) ?? { kind: "null" }, "outcome");
  return i?.kind === "str" && i.value === "instantiated";
}

/**
 * Loads a case's folder, and checks its form (spec/format.md, Checking the corpus): `contract.yaml`, `normalized.yaml`
 * and `compiled.yaml` are there, and `resolved.yaml` exactly when `normalized.yaml` holds no problems; no other file
 * but `instances.yaml`, the tests and `tests/INDEX.md`; each `name` is its folder's or its file's; each `label` and
 * `description` keeps the text rules; `tests/INDEX.md` agrees with the tests; a test has `expect` exactly when it runs
 * at some pinned profile, `resolved` exactly when the case resolves, and an `except` key only for a pinned profile
 * where it runs; and `compiled.yaml` holds what its outcome needs, with its profiles' labels in profile order.
 *
 * A contract's `name`, `label` or `description` at which `normalized.yaml` holds a problem is the input read refuses,
 * and is not held to the form; nor is a hand-written file that YAML can't read, where `normalized.yaml` holds `yaml`
 * at `$case` (conformance/README.md, Runners).
 *
 * @example
 * ```ts
 * const { loaded, issues } = loadCase(folder);
 * issues; // [{ file: "contract.yaml", place: "name", expected: '"rounds"', got: '"round"' }] for a misnamed contract
 * ```
 */
export function loadCase(folder: CaseFolder): LoadedCase {
  const issues: IndexIssue[] = [];
  const files = folder.files;
  for (const path of files.keys()) {
    if (!CASE_FILES.has(path) && !TEST_FILE.test(path)) {
      issues.push({ file: path, place: "(file)", expected: "a file the layout names", got: path });
    }
  }
  const yamlOf = (path: string): YNode | YamlFailure | undefined => {
    const text = files.get(path);
    return text === undefined ? undefined : readYaml(text);
  };
  const required = (path: string): YNode | undefined => {
    const y = yamlOf(path);
    if (y === undefined) issues.push({ file: path, place: "(file)", expected: `${path}`, got: "none" });
    else if (isYamlFailure(y)) issues.push({ file: path, place: "(file)", expected: "YAML", got: y.message });
    else return y;
    return undefined;
  };

  const normalized = required("normalized.yaml");
  const readProblems = normalized === undefined ? undefined : stageProblems(normalized);
  const refused = problemPaths(readProblems);
  const unreadable = refused.has("$case");
  const contractRefused = unreadable || refused.has("$case.contract");

  // The contract.
  let label: string | undefined;
  const contract = yamlOf("contract.yaml");
  if (contract === undefined) {
    issues.push({ file: "contract.yaml", place: "(file)", expected: "contract.yaml", got: "none" });
  } else if (isYamlFailure(contract)) {
    if (!unreadable) issues.push({ file: "contract.yaml", place: "(file)", expected: "YAML", got: contract.message });
  } else if (contract.kind !== "map") {
    if (!contractRefused) {
      issues.push({ file: "contract.yaml", place: "(file)", expected: "a map", got: describeNode(contract) });
    }
  } else {
    const held = (key: string) => !contractRefused && !refused.has(key);
    const check = (i: IndexIssue | undefined) => {
      if (i !== undefined) issues.push(i);
    };
    if (held("name")) check(nameIssue("contract.yaml", entry(contract, "name"), folder.name));
    if (held("label")) {
      check(textIssue("contract.yaml", "label", entry(contract, "label"), true, Label.parse));
      const l = entry(contract, "label");
      if (l?.kind === "str") label = l.value;
    }
    if (held("description")) {
      check(textIssue("contract.yaml", "description", entry(contract, "description"), true, Description.parse));
    }
  }
  const instances = yamlOf("instances.yaml");
  if (instances !== undefined && isYamlFailure(instances) && !unreadable) {
    issues.push({ file: "instances.yaml", place: "(file)", expected: "YAML", got: instances.message });
  }

  // compiled.yaml, and resolved.yaml where read has no problems.
  const compiledNode = required("compiled.yaml");
  const compiled = compiledNode === undefined ? undefined : readCompiled(compiledNode, issues);
  let resolved: YNode | undefined;
  if (normalized !== undefined) {
    if (readProblems === undefined) resolved = required("resolved.yaml");
    else if (files.has("resolved.yaml")) {
      issues.push({
        file: "resolved.yaml",
        place: "(file)",
        expected: "none, since normalized.yaml holds read's problems",
        got: "resolved.yaml",
      });
    }
  }
  const resolves = resolved !== undefined && stageProblems(resolved) === undefined;

  // The tests.
  const order = testOrder(files);
  const tests: CorpusTest[] = [];
  const testLabels = new Map<string, string | undefined>();
  for (const name of order) {
    const file = `tests/${name}.yaml`;
    const y = yamlOf(file) as YNode | YamlFailure;
    if (isYamlFailure(y)) {
      if (!unreadable) issues.push({ file, place: "(file)", expected: "YAML", got: y.message });
      testLabels.set(name, undefined);
      continue;
    }
    if (y.kind !== "map") {
      issues.push({ file, place: "(file)", expected: "a map", got: describeNode(y) });
      testLabels.set(name, undefined);
      continue;
    }
    for (const e of y.entries) {
      if (!TEST_KEYS.includes(e.text)) issues.push({ file, place: e.text, expected: "no such key", got: e.text });
    }
    const n = nameIssue(file, entry(y, "name"), name);
    if (n !== undefined) issues.push(n);
    const l = entry(y, "label");
    const li = textIssue(file, "label", l, true, Label.parse);
    if (li !== undefined) issues.push(li);
    testLabels.set(name, l?.kind === "str" ? l.value : undefined);
    const di = textIssue(file, "description", entry(y, "description"), false, Description.parse);
    if (di !== undefined) issues.push(di);

    const inst = entry(y, "instance");
    const instance = inst?.kind === "str" ? inst.value : undefined;
    const expect = entry(y, "expect");
    const testResolved = entry(y, "resolved");
    const exceptNode = entry(y, "except");
    const except = new Map<string, YNode>();
    if (exceptNode !== undefined && exceptNode.kind !== "map") {
      issues.push({ file, place: "except", expected: "a map", got: describeNode(exceptNode) });
    } else if (exceptNode !== undefined) {
      for (const e of exceptNode.entries) except.set(e.text, e.value);
    }
    if (compiled !== undefined) {
      const runs = compiled.profiles.filter((p) => runsAt(p, instance)).map((p) => p.label);
      if ((expect !== undefined) !== runs.length > 0) {
        issues.push(
          runs.length > 0
            ? { file, place: "expect", expected: `expect, since the test runs at ${runs.join(", ")}`, got: "none" }
            : { file, place: "expect", expected: "none, since the test runs at no pinned profile", got: "expect" },
        );
      }
      for (const label of except.keys()) {
        if (!runs.includes(label)) {
          const expected = "a pinned profile where the test runs";
          issues.push({ file, place: `except.${label}`, expected, got: label });
        }
      }
    }
    if (resolved !== undefined && (testResolved !== undefined) !== resolves) {
      issues.push(
        resolves
          ? { file, place: "resolved", expected: "resolved, since the case resolves", got: "none" }
          : { file, place: "resolved", expected: "none, since the case doesn't resolve", got: "resolved" },
      );
    }
    tests.push({ name, file, resolved: testResolved, expect, except, instance });
  }
  const testIndex = files.get("tests/INDEX.md");
  if (testIndex !== undefined) issues.push(...checkIndex(testIndex, "tests/INDEX.md", ".yaml", testLabels, "test"));

  if (issues.length > 0 || normalized === undefined || compiled === undefined) {
    return { loaded: undefined, issues, label };
  }
  return {
    loaded: {
      id: folder.id,
      document: assembleDocument(files),
      tests,
      normalized,
      readProblems,
      resolved,
      compiled,
    },
    issues,
    label,
  };
}

// ---------------------------------------------------------------------------------------------------------------
// Results and stage files, assembled.

/** Where a result's invocation outcome comes from: a place in its test's file, or `not_run`, which no file writes. */
export type ClaimSource = { readonly place: string } | { readonly notRun: true };

/** A result assembled from the files, with where each invocation's outcome comes from. */
export interface ExpectedResult {
  /** The result, as data. */
  readonly result: ResultMap;
  /** For each test, by name, where its outcome comes from. */
  readonly claims: ReadonlyMap<string, ClaimSource>;
}

function profileData(p: Profile): ResultMap {
  return { level: p.level, extensions: [...p.extensions] };
}

/**
 * A case's result at a pinned profile, assembled from its files (spec/format.md, A case's folder, A case's results):
 * the profile; `compiled.yaml`'s `outcome`, and `problems` or `signature`; the profile's `determination`, `template`
 * and `instances`; and, where the determination is `solvable` and the case has a test, `invocations`: each test's
 * `except` entry for the profile, or else its `expect`, or `not_run` where it doesn't run. An invalid case is
 * pinned at no profile: `pinned` is then `undefined`, and its result, the same at every profile, is given at
 * `profile`.
 *
 * @example
 * ```ts
 * expectedResult(c, c.compiled.profiles[0], c.compiled.profiles[0].profile).result.invocations;
 * // { fits: { outcome: "accepted", … }, unrun: { outcome: "not_run" } }
 * ```
 */
export function expectedResult(c: CorpusCase, pinned: PinnedProfile | undefined, profile: Profile): ExpectedResult {
  const k = c.compiled;
  const out: Record<string, ResultData> = { profile: profileData(profile), outcome: k.outcome };
  const claims = new Map<string, ClaimSource>();
  if (k.problems !== undefined) out.problems = yamlToData(k.problems);
  if (k.signature !== undefined) out.signature = yamlToData(k.signature);
  if (pinned === undefined) return { result: out, claims };
  for (const key of PROFILE_KEYS) {
    const v = entry(pinned.entry, key);
    if (v !== undefined) out[key] = yamlToData(v);
  }
  const determination = entry(entry(pinned.entry, "determination") ?? { kind: "null" }, "outcome");
  if (determination?.kind === "str" && determination.value === "solvable" && c.tests.length > 0) {
    const invocations: Record<string, ResultData> = {};
    for (const t of c.tests) {
      const own = t.except.get(pinned.label);
      if (!runsAt(pinned, t.instance)) {
        invocations[t.name] = { outcome: "not_run" };
        claims.set(t.name, { notRun: true });
      } else if (own !== undefined) {
        invocations[t.name] = yamlToData(own);
        claims.set(t.name, { place: `except.${pinned.label}` });
      } else if (t.expect !== undefined) {
        invocations[t.name] = yamlToData(t.expect);
        claims.set(t.name, { place: "expect" });
      }
    }
    out.invocations = invocations;
  }
  return { result: out, claims };
}

/** A map with its `invocations` replaced by `tests`, `{<name>: <invocation>}`, or left out where there are none. */
function withInvocations(base: YNode, tests: readonly YEntry[]): YNode {
  if (base.kind !== "map") return base;
  const kept = base.entries.filter((e) => e.text !== "invocations");
  return mapNode(tests.length === 0 ? kept : [...kept, str("invocations", mapNode(tests))]);
}

/**
 * The tree to resolve, by stages (spec/format.md, Running a case by stages, 2): `normalized.yaml`'s tree, with each
 * test's `instance` and `given` as its invocation, in the tests' order. Only for a case whose `normalized.yaml`
 * holds a tree.
 *
 * @example
 * ```ts
 * flowText(stagedTree(c, testGivens(c))); // "{contract: {…}, instances: {…}, invocations: {fits: {instance: base, shapes: {x: [6]}}, …}}"
 * ```
 */
export function stagedTree(c: CorpusCase, givens: ReadonlyMap<string, YNode>): YNode {
  return withInvocations(
    c.normalized,
    c.tests.map((t) => str(t.name, givens.get(t.name) ?? mapNode([]))),
  );
}

/**
 * The resolve stage's file to load, by stages (spec/format.md, Running a case by stages, 3): `resolved.yaml`, with
 * each test's `resolved` as its invocation in the system, in the tests' order. Only for a case that resolves.
 *
 * @example
 * ```ts
 * loadSystem(stagedSystem(c)); // { ok: true, resolved: { …, invocations: [fits, apart, unrun] } }
 * ```
 */
export function stagedSystem(c: CorpusCase): YNode {
  const file = c.resolved as YNode;
  if (file.kind !== "map") return file;
  const invocations = c.tests.flatMap((t) => (t.resolved === undefined ? [] : [str(t.name, t.resolved)]));
  return mapNode(
    file.entries.map((e) => (e.text === "system" ? str("system", withInvocations(e.value, invocations)) : e)),
  );
}

/**
 * Each test's invocation as its file gives it, `{instance, shapes}` from its `instance` and `given`, by name: what a
 * run by stages puts back into `normalized.yaml`'s tree.
 *
 * @example
 * ```ts
 * testGivens(c).get("fits"); // the node of {instance: base, shapes: {x: [6]}}
 * ```
 */
export function testGivens(c: CorpusCase): Map<string, YNode> {
  const doc = c.document;
  const out = new Map<string, YNode>();
  if (isYamlFailure(doc)) return out;
  const invocations = entry(doc, "invocations");
  if (invocations?.kind !== "map") return out;
  for (const e of invocations.entries) out.set(e.text, e.value);
  return out;
}
