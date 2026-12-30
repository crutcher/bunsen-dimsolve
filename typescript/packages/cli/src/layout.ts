/**
 * The conformance corpus's layout (spec/format.md, The corpus): a tree of groups, each a folder of cases and groups
 * with an `index.yaml`, and each case a folder of files, read from a corpus given as files in memory, so that this
 * module needs no file system (corpus.ts reads them from disk).
 *
 * - {@link corpusTree} sorts the files into {@link GroupFolder}s and {@link CaseFolder}s, the corpus's own folder
 *   the root group; {@link corpusGroups} and {@link corpusCases} give them in the indexes' order.
 * - {@link checkGroup} checks a group's form, its `index.yaml` against its entries among it (Checking the corpus).
 * - {@link loadCase} checks a case folder's own form, and gives the {@link CorpusCase} it holds, or each way it
 *   breaks the form: a **malformed corpus**, kind `index`. The form includes the case's {@link CaseLevel}, and the
 *   pins' agreement with it; the proof of the level, which needs an implementation, is check.ts's.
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
  compareResults,
  compareText,
  Description,
  type Guarantees,
  isBelow,
  isNameToken,
  isReserved,
  isYamlFailure,
  Label,
  type Profile,
  parseProfileLabel,
  type ResultData,
  type ResultMap,
  readYaml,
  withinProfile,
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

/** A case's folder, `<group>/<name>/` or `<group>/<group>/<name>/`, with its files. */
export interface CaseFolder {
  /** The groups it is in, outermost first: its folder's path from the corpus's, less its own name. */
  readonly groups: readonly string[];
  /** The case's folder name. */
  readonly name: string;
  /** The case's id, its path from the corpus's folder, `/` between folders: `levels/l0/rounds`. */
  readonly id: string;
  /** Each file in the folder, by its path within it, `/` between directories: `contract.yaml`, `tests/a.yaml`. */
  readonly files: ReadonlyMap<string, string>;
}

/** An entry of a group: a case's folder or a group's, by its folder's name. */
export type GroupEntry =
  | { readonly kind: "case"; readonly name: string; readonly folder: CaseFolder }
  | { readonly kind: "group"; readonly name: string; readonly group: GroupFolder };

/** A group's folder, the corpus's own included: its `index.yaml`, and its entries. */
export interface GroupFolder {
  /** The group's path, outermost first: empty for the corpus's own folder. */
  readonly path: readonly string[];
  /** Its id: its path, `/` between folders, or `.` for the corpus's own folder. */
  readonly id: string;
  /** The text of its `index.yaml`, or `undefined` when it has none. */
  readonly index: string | undefined;
  /** Its entries, by their names, compared as text by code point. */
  readonly entries: readonly GroupEntry[];
}

/**
 * One way the corpus breaks its own form: in which file, where in it, what the form needs, and what the file
 * holds. A malformed corpus's difference, kind `index`.
 */
export interface IndexIssue {
  /** The file, relative to its case's folder or its group's; `(folder)` for the folder itself. */
  readonly file: string;
  /** Where in the file: a key's path, `entries[i]`, or `(file)` for the file as a whole. */
  readonly place: string;
  /** What the form needs there. */
  readonly expected: string;
  /** What is there. */
  readonly got: string;
}

/** The deepest a group may be, below the corpus's own folder (spec/format.md, Groups). */
export const GROUP_DEPTH = 2;

interface GroupBuild {
  index: string | undefined;
  readonly groups: Map<string, GroupBuild>;
  readonly cases: Map<string, Map<string, string>>;
}

function newGroup(): GroupBuild {
  return { index: undefined, groups: new Map(), cases: new Map() };
}

function getOr<K, V>(m: Map<K, V>, k: K, make: () => V): V {
  let v = m.get(k);
  if (v === undefined) {
    v = make();
    m.set(k, v);
  }
  return v;
}

function groupFolder(path: readonly string[], b: GroupBuild): GroupFolder {
  const entries: GroupEntry[] = [
    ...[...b.groups].map(([name, g]): GroupEntry => ({ kind: "group", name, group: groupFolder([...path, name], g) })),
    ...[...b.cases].map(
      ([name, files]): GroupEntry => ({
        kind: "case",
        name,
        folder: { groups: path, name, id: [...path, name].join("/"), files },
      }),
    ),
  ].sort((a, c) => compareText(a.name, c.name));
  return { path, id: path.length === 0 ? "." : path.join("/"), index: b.index, entries };
}

/**
 * Sorts a corpus's files into its tree (spec/format.md, Groups): a folder that holds a `contract.yaml` is a case,
 * with every file under it; any other folder is a group, the corpus's own folder the root, with its `index.yaml`.
 * A group's other files, such as `README.md`, are no entry's, and are not read; nor is a file or folder whose name
 * begins with `.`.
 *
 * @example
 * ```ts
 * corpusTree([{ path: "index.yaml", text: "…" }, { path: "l0/rounds/contract.yaml", text: "" }]);
 * // { path: [], id: ".", index: "…", entries: [{ kind: "group", name: "l0", group: { entries: [{ kind: "case", … }] } }] }
 * ```
 */
export function corpusTree(files: readonly CorpusFile[]): GroupFolder {
  const visible = files.filter((f) => !f.path.split("/").some((p) => p.startsWith(".")));
  const caseDirs = new Set(
    visible.flatMap((f) => {
      const parts = f.path.split("/");
      return parts.length > 1 && parts[parts.length - 1] === "contract.yaml" ? [parts.slice(0, -1).join("/")] : [];
    }),
  );
  const root = newGroup();
  for (const f of visible) {
    const parts = f.path.split("/");
    let group = root;
    let placed = false;
    for (let i = 0; i < parts.length - 1 && !placed; i++) {
      const name = parts[i] as string;
      if (caseDirs.has(parts.slice(0, i + 1).join("/"))) {
        getOr(group.cases, name, () => new Map()).set(parts.slice(i + 1).join("/"), f.text);
        placed = true;
      } else {
        group = getOr(group.groups, name, newGroup);
      }
    }
    if (!placed && parts[parts.length - 1] === "index.yaml") group.index = f.text;
  }
  return groupFolder([], root);
}

/** A group's entries in its index's order: those it names, then the rest, by name. */
function orderedEntries(g: GroupFolder): GroupEntry[] {
  const byName = new Map(g.entries.map((e) => [e.name, e]));
  const listed =
    g.index === undefined ? [] : (readIndex(g.index, "index.yaml", "group").entries ?? []).map((e) => e.name);
  return indexOrder([...byName.keys()], listed).map((n) => byName.get(n) as GroupEntry);
}

/**
 * Every group of the corpus, in the indexes' order: the corpus's own folder first, then each group before its own
 * entries, a group's entries in its `index.yaml`'s order, and those it doesn't name after them, by name.
 *
 * @example
 * ```ts
 * corpusGroups(corpusTree(files)).map((g) => g.id); // [".", "examples", "docs", …, "levels", "levels/l3", …]
 * ```
 */
export function corpusGroups(root: GroupFolder): GroupFolder[] {
  return [root, ...orderedEntries(root).flatMap((e) => (e.kind === "group" ? corpusGroups(e.group) : []))];
}

/**
 * Every case of the corpus, in the indexes' order: each group's entries in its `index.yaml`'s order, and those it
 * doesn't name after them, by name, a group's cases where the group is.
 *
 * @example
 * ```ts
 * corpusCases(corpusTree(files)).map((c) => c.id); // ["levels/l0/ground", "levels/l2/blocks", …]
 * ```
 */
export function corpusCases(root: GroupFolder): CaseFolder[] {
  return orderedEntries(root).flatMap((e) => (e.kind === "case" ? [e.folder] : corpusCases(e.group)));
}

// ---------------------------------------------------------------------------------------------------------------
// Index files.

/** Which index a file is: a group's, `title` and `entries`, or a case's tests', `entries` alone. */
type IndexKind = "group" | "tests";

/** An entry of an index that is a string: its name, and its place in `entries`, from 0. */
interface IndexEntry {
  readonly name: string;
  readonly at: number;
}

/** An index, read: each way it breaks the form, and its entries that are strings, or none where it has no list. */
interface ReadIndex {
  readonly issues: readonly IndexIssue[];
  readonly entries: readonly IndexEntry[] | undefined;
}

/**
 * Reads an index's form (spec/format.md, Checking the corpus): a map with only `entries`, a list of names, and, for
 * a group's, `title`, one line by the text rules.
 */
function readIndex(text: string, file: string, kind: IndexKind): ReadIndex {
  const node = readYaml(text);
  if (isYamlFailure(node)) {
    return { issues: [{ file, place: "(file)", expected: "YAML", got: node.message }], entries: undefined };
  }
  if (node.kind !== "map") {
    return { issues: [{ file, place: "(file)", expected: "a map", got: describeNode(node) }], entries: undefined };
  }
  const issues: IndexIssue[] = [];
  const keys = kind === "group" ? ["title", "entries"] : ["entries"];
  for (const e of node.entries) {
    if (!keys.includes(e.text)) issues.push({ file, place: e.text, expected: "no such key", got: e.text });
  }
  if (kind === "group") {
    const t = textIssue(file, "title", entry(node, "title"), true, Label.parse);
    if (t !== undefined) issues.push(t);
  }
  const list = entry(node, "entries");
  if (list?.kind !== "seq") {
    const got = list === undefined ? "none" : describeNode(list);
    return { issues: [...issues, { file, place: "entries", expected: "a list of names", got }], entries: undefined };
  }
  const entries: IndexEntry[] = [];
  for (const [at, item] of list.items.entries()) {
    if (item.kind === "str") entries.push({ name: item.value, at });
    else issues.push({ file, place: `entries[${at}]`, expected: "a name", got: describeNode(item) });
  }
  return { issues, entries };
}

/**
 * Checks an index (spec/format.md, Checking the corpus): its form, and, where it has a list of entries, their
 * agreement with its items both ways.
 */
function indexIssues(
  text: string,
  file: string,
  kind: IndexKind,
  items: readonly string[],
  what: string,
): IndexIssue[] {
  const index = readIndex(text, file, kind);
  return [...index.issues, ...(index.entries === undefined ? [] : checkEntries(file, items, index.entries, what))];
}

/**
 * Checks an index's entries against its items, both ways (spec/format.md, Checking the corpus): each entry names an
 * item, and no earlier entry names it; then each item that no entry names.
 */
function checkEntries(
  file: string,
  items: readonly string[],
  entries: readonly IndexEntry[],
  what: string,
): IndexIssue[] {
  const issues: IndexIssue[] = [];
  const seen = new Set<string>();
  for (const { name, at } of entries) {
    const place = `entries[${at}]`;
    if (!items.includes(name))
      issues.push({ file, place, expected: `the name of a ${what}`, got: `${name}, no ${what}` });
    else if (seen.has(name)) issues.push({ file, place, expected: `${name} named once`, got: `${name} named again` });
    seen.add(name);
  }
  for (const name of items) {
    if (!seen.has(name)) issues.push({ file, place: "entries", expected: `an entry for ${name}`, got: "none" });
  }
  return issues;
}

/** The items in an index's order: those it names, in its order, then the rest, by name. */
function indexOrder(items: readonly string[], listed: readonly string[]): string[] {
  const first = [...new Set(listed.filter((n) => items.includes(n)))];
  return [...first, ...items.filter((n) => !first.includes(n)).sort(compareText)];
}

/**
 * Checks a group's form (spec/format.md, Checking the corpus): its name keeps the rules of a name, and it is at most
 * two deep; the corpus's own folder holds no case; and its `index.yaml` is there, a map with only `title`, one line
 * by the text rules, and `entries`, which agree with its entries both ways.
 *
 * @example
 * ```ts
 * const l0 = corpusGroups(corpusTree(files)).find((g) => g.id === "l0");
 * checkGroup(l0); // [{ file: "index.yaml", place: "entries", expected: "an entry for rounds", got: "none" }]
 * // where l0/index.yaml is "title: L0\nentries: []\n", and l0/rounds/contract.yaml is there
 * ```
 */
export function checkGroup(g: GroupFolder): IndexIssue[] {
  const issues: IndexIssue[] = [];
  const name = g.path[g.path.length - 1];
  if (name !== undefined && (!isNameToken(name) || isReserved(name))) {
    issues.push({
      file: "(folder)",
      place: "name",
      expected: "a name, by the rules of a name",
      got: JSON.stringify(name),
    });
  }
  if (g.path.length > GROUP_DEPTH) {
    issues.push({
      file: "(folder)",
      place: "(path)",
      expected: `a group at most ${GROUP_DEPTH} deep`,
      got: `${g.path.length} deep`,
    });
  }
  if (g.path.length === 0) {
    for (const e of g.entries) {
      if (e.kind === "case") {
        const expected = "a group, since the corpus's entries are groups";
        issues.push({ file: `${e.name}/`, place: "(folder)", expected, got: "a case" });
      }
    }
  }
  if (g.index === undefined) {
    issues.push({ file: "index.yaml", place: "(file)", expected: "a group's index.yaml", got: "none" });
    return issues;
  }
  const items = g.entries.map((e) => e.name);
  return [...issues, ...indexIssues(g.index, "index.yaml", "group", items, "case or group")];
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
const TEST_INDEX = "tests/index.yaml";

/** The names of a case folder's tests, `tests/<name>.yaml` but `tests/index.yaml`, by name. */
function testNames(files: ReadonlyMap<string, string>): string[] {
  return [...files.keys()]
    .flatMap((p) => {
      const m = TEST_FILE.exec(p);
      return m === null || p === TEST_INDEX ? [] : [m[1] as string];
    })
    .sort(compareText);
}

/**
 * The tests' names, in the tests' order (spec/format.md, A case's folder, Order): `tests/index.yaml`'s `entries`,
 * where there is one, then any test it doesn't name, by name; with no index, their names' order, compared as text
 * by code point.
 *
 * @example
 * ```ts
 * testOrder(new Map([["tests/b.yaml", ""], ["tests/a.yaml", ""]])); // ["a", "b"]
 * testOrder(new Map([["tests/b.yaml", ""], ["tests/a.yaml", ""], ["tests/index.yaml", "entries: [b, a]\n"]]));
 * // ["b", "a"]
 * ```
 */
export function testOrder(files: ReadonlyMap<string, string>): string[] {
  const names = testNames(files);
  const index = files.get(TEST_INDEX);
  if (index === undefined) return names;
  return indexOrder(
    names,
    (readIndex(index, TEST_INDEX, "tests").entries ?? []).map((e) => e.name),
  );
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

/**
 * A valid case's level (spec/format.md, A case's level): the profile that solves it while no profile below it does,
 * with its label, or `never`, where no profile solves it.
 */
export type CaseLevel =
  | { readonly kind: "profile"; readonly label: string; readonly profile: Profile }
  | { readonly kind: "never" };

/** `compiled.yaml`: what the results share, and each pinned profile's own parts. */
export interface Compiled {
  /** The case's level, when it is valid. */
  readonly level: CaseLevel | undefined;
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
  /** The case's id, its path: `levels/l0/rounds`. */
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

/** What loading a case's folder gives: the case, or each way the folder breaks the form. */
export interface LoadedCase {
  /** The case, or `undefined` for a malformed folder. */
  readonly loaded: CorpusCase | undefined;
  /** Each way the folder breaks the form. */
  readonly issues: readonly IndexIssue[];
}

const TEST_KEYS = ["name", "label", "description", "instance", "given", "resolved", "expect", "except"];
const COMPILED_KEYS = ["level", "outcome", "problems", "signature", "profiles"];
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

/** Every guarantee: the corpus's own form is checked apart from any implementation, so in full. */
const IN_FULL: Guarantees = { diagnostics: true, pruning: true, stages: true };

/** A pin's determination's outcome, where it has one. */
function determinationOf(pinned: PinnedProfile): string | undefined {
  const outcome = entry(entry(pinned.entry, "determination") ?? { kind: "null" }, "outcome");
  return outcome?.kind === "str" ? outcome.value : undefined;
}

/** A case's level's label: a profile's, or `never`. */
function levelLabel(level: CaseLevel): string {
  return level.kind === "never" ? "never" : level.label;
}

/** Reads `compiled.yaml`'s `level`: a profile's label, or `never`; or `undefined`, with its issue pushed. */
function readLevel(node: YNode, issues: IndexIssue[]): CaseLevel | undefined {
  const file = "compiled.yaml";
  const first = node.kind === "map" ? node.entries[0]?.text : undefined;
  if (first !== "level") issues.push({ file, place: "level", expected: "level, first", got: `level after ${first}` });
  const level = entry(node, "level");
  if (level?.kind === "str" && level.value === "never") return { kind: "never" };
  const profile = level?.kind === "str" ? parseProfileLabel(level.value) : undefined;
  if (level?.kind === "str" && profile !== undefined) return { kind: "profile", label: level.value, profile };
  const got = level === undefined ? "none" : describeNode(level);
  issues.push({ file, place: "level", expected: "a profile's label, or never", got });
  return undefined;
}

/**
 * Checks the pins against the case's level (spec/format.md, A case's level, Pins). Where the level is pinned, it is
 * the lowest pin: every pin is at or above it, and its determination is `solvable`. Otherwise, where it is
 * `never` or a profile not pinned, no pin is at or above it, none is `solvable`, and there is at least one. Either
 * way, each pin's result changes from every pin below it, as results are compared, so that a `needs` or an `at`
 * alone is no change.
 */
function pinIssues(level: CaseLevel, profiles: readonly PinnedProfile[]): IndexIssue[] {
  const file = "compiled.yaml";
  const label = levelLabel(level);
  const issues: IndexIssue[] = [];
  const atLevel = level.kind === "profile" ? profiles.find((p) => p.label === level.label) : undefined;
  if (atLevel !== undefined && level.kind === "profile") {
    for (const p of profiles) {
      if (!withinProfile(level.profile, p.profile)) {
        const expected = `a pin at or above the case's level, ${label}`;
        issues.push({ file, place: `profiles.${p.label}`, expected, got: `${p.label}, not above it` });
      }
    }
    const outcome = determinationOf(atLevel);
    if (outcome !== "solvable") {
      issues.push({
        file,
        place: `profiles.${label}.determination.outcome`,
        expected: "solvable, at the case's level",
        got: outcome ?? "none",
      });
    }
  } else {
    if (profiles.length === 0) {
      const expected = `a pin below the case's level, ${label}, since it is not pinned there`;
      issues.push({ file, place: "profiles", expected, got: "none" });
    }
    for (const p of profiles) {
      if (level.kind === "profile" && withinProfile(level.profile, p.profile)) {
        const expected = `no pin above the case's level, ${label}, since it is not pinned there`;
        issues.push({ file, place: `profiles.${p.label}`, expected, got: p.label });
      } else if (determinationOf(p) === "solvable") {
        const expected = `a determination that isn't solvable, below the case's level, ${label}`;
        issues.push({ file, place: `profiles.${p.label}.determination.outcome`, expected, got: "solvable" });
      }
    }
  }
  for (const p of profiles) {
    for (const q of profiles) {
      if (
        isBelow(q.profile, p.profile) &&
        compareResults(yamlToData(q.entry), yamlToData(p.entry), IN_FULL).length === 0
      ) {
        issues.push({
          file,
          place: `profiles.${p.label}`,
          expected: `a result that changes from ${q.label}'s, a pin below it`,
          got: `the same determination, template and instances as ${q.label}`,
        });
      }
    }
  }
  return issues;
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
  present("level", valid);
  present("problems", !valid);
  present("signature", valid);
  present("profiles", valid);
  const level = valid && entry(node, "level") !== undefined ? readLevel(node, issues) : undefined;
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
  if (level !== undefined) {
    const pins = pinIssues(level, profiles);
    issues.push(...pins);
    if (pins.length > 0) return undefined;
  }
  return {
    level,
    outcome: outcome.value,
    problems: entry(node, "problems"),
    signature: entry(node, "signature"),
    profiles,
  };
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
 * Whether a call can run at a pinned profile (spec/format.md, A case's level, Tests): the determination there is
 * `solvable`, and the case has no instances, or one of them is `instantiated`. A case has a test where a call can run.
 *
 * @example
 * ```ts
 * callCanRun(c.compiled.profiles[1]); // true: L1 solves it, and base is instantiated
 * ```
 */
export function callCanRun(pinned: PinnedProfile): boolean {
  if (determinationOf(pinned) !== "solvable") return false;
  const instances = entry(pinned.entry, "instances");
  if (instances?.kind !== "map" || instances.entries.length === 0) return true;
  return instances.entries.some((e) => {
    const outcome = entry(e.value, "outcome");
    return outcome?.kind === "str" && outcome.value === "instantiated";
  });
}

/**
 * Loads a case's folder, and checks its form (spec/format.md, Checking the corpus): `contract.yaml`, `normalized.yaml`
 * and `compiled.yaml` are there, and `resolved.yaml` exactly when `normalized.yaml` holds no problems; a file the
 * layout doesn't name is not read; each `name` is its folder's or its file's; each `label` and `description` keeps
 * the text rules; `tests/index.yaml`, where there is one, is a map with only `entries`, which agree with the tests
 * both ways; a test has `expect` exactly when it runs at some pinned profile, `resolved` exactly when the case
 * resolves, and an `except` key only for a pinned profile where it runs; the case has a test where a call can run at
 * a pin ({@link callCanRun}); and `compiled.yaml` holds what its outcome needs, with a valid case's `level` first, a
 * profile's label or `never`, its profiles' labels in profile order, and its pins keeping the rules of the level
 * (spec/format.md, A case's level, Pins). Whether the level is proven is the runner's (check.ts).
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
    if (held("label")) check(textIssue("contract.yaml", "label", entry(contract, "label"), true, Label.parse));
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
  for (const name of order) {
    const file = `tests/${name}.yaml`;
    const y = yamlOf(file) as YNode | YamlFailure;
    if (isYamlFailure(y)) {
      if (!unreadable) issues.push({ file, place: "(file)", expected: "YAML", got: y.message });
      continue;
    }
    if (y.kind !== "map") {
      issues.push({ file, place: "(file)", expected: "a map", got: describeNode(y) });
      continue;
    }
    for (const e of y.entries) {
      if (!TEST_KEYS.includes(e.text)) issues.push({ file, place: e.text, expected: "no such key", got: e.text });
    }
    const n = nameIssue(file, entry(y, "name"), name);
    if (n !== undefined) issues.push(n);
    const li = textIssue(file, "label", entry(y, "label"), true, Label.parse);
    if (li !== undefined) issues.push(li);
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
  if (compiled !== undefined && order.length === 0) {
    const callable = compiled.profiles.find(callCanRun);
    if (callable !== undefined) {
      const expected = `a test, since a call can run at ${callable.label}`;
      issues.push({ file: "tests/", place: "(folder)", expected, got: "none" });
    }
  }
  const testIndex = files.get(TEST_INDEX);
  if (testIndex !== undefined) {
    issues.push(...indexIssues(testIndex, TEST_INDEX, "tests", testNames(files), "test"));
  }

  if (issues.length > 0 || normalized === undefined || compiled === undefined) {
    return { loaded: undefined, issues };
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
