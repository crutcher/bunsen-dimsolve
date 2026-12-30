/**
 * Case folders built in memory, for the layout's and the runner's tests: a case document, single, split into the
 * files of the corpus's layout (spec/format.md, A case's folder), with the stage files and the results that this
 * implementation gives for it. The inverse of what layout.ts assembles. Test-only: the build leaves this directory
 * out, and nothing here writes a file to disk.
 *
 * @module
 */
import {
  compareProfiles,
  type Profile,
  profileLabel,
  type ResultData,
  type ResultMap,
  readCaseNode,
  readStageData,
  resolveCase,
  resolveStageData,
  runRead,
  Written,
  writeYaml,
  type YNode,
} from "@caliper-contracts/core";
import type { CorpusFile } from "../layout.js";

/** A YAML value as one line of flow-style text, each scalar of the kind it was read as. */
export function flowText(node: YNode): string {
  return writeYaml({ v: new Written(node) }).slice("v: ".length);
}

function entry(node: YNode, key: string): YNode | undefined {
  return node.kind === "map" ? node.entries.find((e) => e.text === key)?.value : undefined;
}

function without(m: ResultMap, key: string): ResultMap {
  const { [key]: _, ...rest } = m;
  return rest;
}

/** Whether two values of result data are the same, as YAML writes them. */
function same(a: ResultData | undefined, b: ResultData | undefined): boolean {
  if (a === undefined || b === undefined) return a === b;
  return writeYaml({ v: a }) === writeYaml({ v: b });
}

/** How to lay a case out. */
export interface FolderOptions {
  /** Whether to write `tests/index.yaml`, listing the tests in the document's order. */
  readonly index: boolean;
  /** Each test's label, by name: by default, its name. */
  readonly testLabel?: (name: string) => string;
  /** A change to the result at a profile, by its label, before it is split into files: by default, none. */
  readonly alter?: (label: string, result: ResultMap) => ResultMap;
}

/**
 * Splits a case document into a case folder's files, blessed by this implementation at each of `profiles`, as
 * bless would write them: `contract.yaml`, `instances.yaml`, a test for each invocation, `normalized.yaml`,
 * `resolved.yaml` where read has no problems, and `compiled.yaml`. A test's `expect` is its outcome at the first
 * profile where it runs, and `except` each later one's where that differs. An invalid case is pinned at none.
 *
 * @example
 * ```ts
 * caseFolderFiles(doc, [{ level: "L0", extensions: [] }], { index: false }).get("compiled.yaml");
 * // "outcome: valid\nsignature: …\nprofiles:\n  L0: …"
 * ```
 */
export function caseFolderFiles(doc: YNode, profiles: readonly Profile[], options: FolderOptions): Map<string, string> {
  const files = new Map<string, string>();
  const contract = entry(doc, "contract");
  const instances = entry(doc, "instances");
  const invocations = entry(doc, "invocations");
  if (contract !== undefined) files.set("contract.yaml", `${flowText(contract)}`);
  if (instances !== undefined) files.set("instances.yaml", `${flowText(instances)}`);

  const read = readCaseNode(doc);
  files.set("normalized.yaml", writeYaml(without(readStageData(read), "invocations")));
  const resolved = read.ok ? resolveStageData(resolveCase(read.tree)) : undefined;
  const system = resolved?.system as ResultMap | undefined;
  if (resolved !== undefined) {
    files.set(
      "resolved.yaml",
      writeYaml(system === undefined ? resolved : { ...resolved, system: without(system, "invocations") }),
    );
  }

  const pinned = [...profiles].sort(compareProfiles);
  const results = pinned.map((p) => {
    const label = profileLabel(p);
    const result = runRead(read, p);
    return { label, result: options.alter?.(label, result) ?? result };
  });
  const first = results[0]?.result ?? runRead(read, { level: "L0", extensions: [] });
  const valid = first.outcome === "valid";
  const compiled: Record<string, ResultData> = { outcome: first.outcome as string };
  if (valid) {
    compiled.signature = first.signature as ResultData;
    const entries: Record<string, ResultData> = {};
    for (const { label, result } of results) {
      entries[label] = {
        determination: result.determination as ResultData,
        template: result.template as ResultData,
        ...(result.instances === undefined ? {} : { instances: result.instances }),
      };
    }
    compiled.profiles = entries;
  } else {
    compiled.problems = first.problems as ResultData;
  }
  files.set("compiled.yaml", writeYaml(compiled));

  const names: string[] = [];
  for (const e of invocations?.kind === "map" ? invocations.entries : []) {
    const name = e.text;
    names.push(name);
    const test: Record<string, ResultData> = { name, label: options.testLabel?.(name) ?? name };
    const instance = entry(e.value, "instance");
    const shapes = entry(e.value, "shapes");
    if (instance !== undefined) test.instance = new Written(instance);
    if (shapes !== undefined) test.given = new Written(shapes);
    const own = (system?.invocations as ResultMap | undefined)?.[name];
    if (own !== undefined) test.resolved = own;
    const outcomes = valid
      ? results.flatMap(({ label, result }) => {
          const o = (result.invocations as ResultMap | undefined)?.[name] as ResultMap | undefined;
          return o === undefined || o.outcome === "not_run" ? [] : [{ label, o }];
        })
      : [];
    const [head, ...rest] = outcomes;
    if (head !== undefined) {
      test.expect = head.o;
      const except: Record<string, ResultData> = {};
      for (const { label, o } of rest) if (!same(o, head.o)) except[label] = o;
      if (Object.keys(except).length > 0) test.except = except;
    }
    files.set(`tests/${name}.yaml`, writeYaml(test));
  }
  if (options.index) files.set("tests/index.yaml", indexText(undefined, names));
  return files;
}

/** An `index.yaml`'s text: its `title`, where it has one, and its `entries`, in order. */
export function indexText(title: string | undefined, entries: readonly string[]): string {
  const list = entries.length === 0 ? "entries: []\n" : `entries:\n${entries.map((e) => `  - ${e}\n`).join("")}`;
  return `${title === undefined ? "" : `title: ${JSON.stringify(title)}\n`}${list}`;
}

/**
 * A corpus of one group, `group`, holding the given case folders, each by name, in that order: the corpus's
 * `index.yaml`, naming the group, the group's, naming its cases, and the cases' files.
 */
export function corpusOf(group: string, cases: ReadonlyMap<string, ReadonlyMap<string, string>>): CorpusFile[] {
  const files: CorpusFile[] = [
    { path: "index.yaml", text: indexText("The corpus", [group]) },
    { path: `${group}/index.yaml`, text: indexText(`The group ${group}`, [...cases.keys()]) },
  ];
  for (const [name, folder] of cases) {
    for (const [path, text] of folder) files.push({ path: `${group}/${name}/${path}`, text });
  }
  return files;
}

/**
 * A small valid case for the tests: a parameter `k`, two instances, `base` instantiated and `zero` refused, and three
 * tests, `fits` accepted, `apart` rejected, and `unrun` of `zero`, never run. L0 can't solve it: `b` is solved by
 * inverting `[$mul, b, k]`, so it is pinned at L0, `beyond_profile`, and at L1.
 */
export const BASE_CASE = `contract:
  name: one
  label: One variable, times a parameter
  description: |
    A variable read from a dim, through a parameter.
  params: {k: {domain: int, ge: 1}}
  for_some: {b: {domain: int, ge: 1}}
  accepts: {x: [[$mul, b, k]]}
  yields: {y: [[$add, b, k]]}
instances:
  base: {k: 2}
  zero: {k: 0}
invocations:
  fits: {instance: base, shapes: {x: [6]}}
  apart: {instance: base, shapes: {x: [7]}}
  unrun: {instance: zero, shapes: {x: [6]}}
`;
