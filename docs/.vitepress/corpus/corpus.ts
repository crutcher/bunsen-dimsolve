/**
 * The conformance corpus, read from `conformance/` at build time for the site's generated pages: its groups, in the
 * order of their `index.yaml`s, depth first, each with its README and its entries in order, and each case's files
 * (spec/format.md, The corpus). A case keeps the text of each file as written, for the pages to show, and the parts
 * a page states in words: its label and description, its pinned profiles, and each test's claim at each of them.
 *
 * The runners check the corpus's form; this module reads a corpus that passes, and throws, naming the file, where
 * what it needs is not there. render.ts writes the pages, and guide.ts checks the guide's template against the
 * cases.
 *
 * @module
 */
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Document, isMap, isScalar, type Node, parseDocument } from "yaml";
import { verdict } from "./verdict.ts";
import { onlyKeys, withoutKeys } from "./yamltext.ts";

/** The repository, for links to the corpus's files and the spec. */
export const REPO = "https://github.com/zspacelabs/caliper-contracts";

/** The corpus's root, `conformance/`. */
export const CORPUS_ROOT = fileURLToPath(new URL("../../../conformance/", import.meta.url));

/** A profile a case is pinned at, from `compiled.yaml`. */
export interface PinnedProfile {
  /** The profile's label: `L2`, `L5-latent`. */
  readonly label: string;
  /** The determination's outcome there: `solvable`, `beyond_profile`, `undetermined`. */
  readonly determination: string;
  /** The determination in a few words: `solvable at L4`, `needs L4`. */
  readonly verdict: string;
  /** Each instance's outcome there, by name, in a few words: `instantiated`, `refused: membership at $values.k`. */
  readonly instances: ReadonlyMap<string, string>;
  /** Each instance's outcome, by name: `instantiated`, `refused`. */
  readonly instanceOutcomes: ReadonlyMap<string, string>;
}

/** A test's claim at one pinned profile. */
export type Claim =
  /** The test runs there, and claims this outcome: from `expect`, or from its `except` entry for the profile. */
  | { readonly kind: "runs"; readonly from: "expect" | "except"; readonly outcome: string; readonly detail: string }
  /** The determination is solvable, but the test's instance is not instantiated there: `not_run`. */
  | { readonly kind: "not_run"; readonly instance: string; readonly instanceOutcome: string }
  /** The determination isn't solvable there, so no test runs: the determination, in words, `needs L4`. */
  | { readonly kind: "no_run"; readonly determination: string };

/** A test of a case, `tests/<name>.yaml`. */
export interface CorpusTest {
  /** Its name, its file's. */
  readonly name: string;
  /** Its label. */
  readonly label: string;
  /** Its description, Markdown, where it has one. */
  readonly description: string | undefined;
  /** Its invocation as written: its `instance` and `given` lines. */
  readonly invocation: string;
  /** Its instance, where it names one. */
  readonly instance: string | undefined;
  /** Its claim at each pinned profile, by label, in profile order. */
  readonly claims: ReadonlyMap<string, Claim>;
}

/** A case of the corpus: its folder, `<group>/<name>/`. */
export interface CorpusCase {
  /** Its path: `<group>/<name>`. */
  readonly id: string;
  /** The path of the group it is in, such as `levels/l0`. */
  readonly group: string;
  /** The case's name, its folder's. */
  readonly name: string;
  /** Its contract's label, or its name where the contract holds none that read accepts. */
  readonly label: string;
  /** Its contract's description, Markdown, where it is a string. */
  readonly description: string | undefined;
  /** `contract.yaml`, as written. */
  readonly contract: string;
  /** `contract.yaml` less its `name`, `label` and `description`, where read accepts the case; else as written. */
  readonly contractBody: string;
  /** `instances.yaml`, as written, where there is one. */
  readonly instances: string | undefined;
  /** The tests, in the tests' order. */
  readonly tests: readonly CorpusTest[];
  /** `compiled.yaml`'s `outcome`. */
  readonly outcome: "valid" | "invalid";
  /** `compiled.yaml`'s `problems`, as YAML, for an invalid case. */
  readonly problems: string | undefined;
  /** `compiled.yaml`'s `signature`, as YAML, for a valid case. */
  readonly signature: string | undefined;
  /** The profiles it is pinned at, in profile order. */
  readonly profiles: readonly PinnedProfile[];
}

/** An entry of a group: a case, or a group in it. */
export type CorpusEntry =
  | { readonly kind: "case"; readonly case: CorpusCase }
  | { readonly kind: "group"; readonly group: CorpusGroup };

/** A group of the corpus: a folder with an `index.yaml`, the corpus's own folder included. */
export interface CorpusGroup {
  /** Its path in the corpus, `/` between folders, such as `levels/l0`; `""` for the corpus's own folder. */
  readonly name: string;
  /** Its title, from its `index.yaml`. */
  readonly title: string;
  /** Its `README.md`, less its first heading, Markdown as written, where it has one. */
  readonly readme: string | undefined;
  /** Its entries, in its `index.yaml`'s order. */
  readonly entries: readonly CorpusEntry[];
  /** The cases directly in it, in order. */
  readonly cases: readonly CorpusCase[];
}

/** The corpus: its own folder's group, every other group, depth first, and every case, by id. */
export interface Corpus {
  /** The corpus's own folder. */
  readonly root: CorpusGroup;
  /** Every group but the root, depth first, each before the groups in it, in the indexes' order. */
  readonly groups: readonly CorpusGroup[];
  /** Every case, by id. */
  readonly cases: ReadonlyMap<string, CorpusCase>;
}

/** Compares text by code point, as the spec orders names. */
export function compareText(a: string, b: string): number {
  const x = [...a];
  const y = [...b];
  for (let i = 0; i < Math.min(x.length, y.length); i++) {
    const d = (x[i]?.codePointAt(0) ?? 0) - (y[i]?.codePointAt(0) ?? 0);
    if (d !== 0) return d;
  }
  return x.length - y.length;
}

/**
 * Makes a Markdown text's relative links absolute, as links to the repository's files: `../spec/format.md` read from
 * `conformance/README.md` is the spec's page on GitHub.
 *
 * @example
 * ```ts
 * absoluteLinks("[format](../spec/format.md#the-corpus)", "conformance/README.md");
 * // "[format](https://github.com/zspacelabs/caliper-contracts/blob/main/spec/format.md#the-corpus)"
 * ```
 */
export function absoluteLinks(markdown: string, from: string): string {
  const base = `${REPO}/blob/main/${from}`;
  return markdown.replace(/\]\(([^)\s]+)\)/g, (whole, target: string) =>
    /^([a-z]+:|#|\/)/i.test(target) ? whole : `](${new URL(target, base).href})`,
  );
}

/** Reads an `index.yaml`: its `title`, where it has one, and its `entries`, in order. */
export function readIndex(text: string, file: string): { title: string | undefined; entries: string[] } {
  const doc = yamlDoc(text);
  const entries = doc?.toJS()?.entries;
  if (!Array.isArray(entries) || !entries.every((e) => typeof e === "string"))
    throw new Error(`${file}: entries must be a list of names`);
  return { title: str(doc, "title"), entries };
}

/** A group's `README.md`, less its first heading: what the group is for. */
export function readmeBody(text: string): string {
  return text.replace(/^# .*\n+/, "").trim();
}

/** A YAML file's document, or `undefined` where YAML can't read it. */
function yamlDoc(text: string): Document | undefined {
  const doc = parseDocument(text, { version: "1.2", uniqueKeys: true, intAsBigInt: true });
  return doc.errors.length === 0 ? doc : undefined;
}

/** A node as YAML text, its flow and block style as written. */
export function nodeText(node: unknown): string {
  const doc = new Document();
  doc.contents = node as Node;
  return doc.toString({ lineWidth: 0, flowCollectionPadding: false }).trimEnd();
}

function str(doc: Document | undefined, key: string): string | undefined {
  const v = doc?.get(key);
  return typeof v === "string" ? v : undefined;
}

function read(dir: string, file: string): string {
  return readFileSync(join(dir, file), "utf8");
}

function readOptional(dir: string, file: string): string | undefined {
  const path = join(dir, file);
  return existsSync(path) ? readFileSync(path, "utf8") : undefined;
}

/** A plain value of a node, numbers as text. */
function plain(node: unknown): unknown {
  const doc = new Document();
  doc.contents = node as Node;
  return JSON.parse(JSON.stringify(doc.toJS(), (_, v) => (typeof v === "bigint" ? v.toString() : v)));
}

function instanceWords(outcome: Record<string, unknown>): string {
  const o = String(outcome.outcome);
  if (o === "refused") {
    const value = outcome.value === undefined ? "" : `, value ${String(outcome.value)}`;
    return `refused: ${String(outcome.check)} at ${String(outcome.at)}${value}`;
  }
  if (o === "unsolvable") {
    const free = (outcome.free as string[] | undefined) ?? [];
    return free.length === 0 ? "unsolvable" : `unsolvable: ${free.join(", ")} free`;
  }
  return o;
}

function readProfiles(compiled: Document, file: string): PinnedProfile[] {
  const profiles = compiled.get("profiles", true);
  if (profiles === undefined) return [];
  if (!isMap(profiles)) throw new Error(`${file}: profiles is not a map`);
  return profiles.items.map((pair) => {
    const label = String(isScalar(pair.key) ? pair.key.value : pair.key);
    const entry = plain(pair.value) as {
      determination: { outcome: string; needs?: { level: string; extensions: string[] }; free?: string[] };
      instances?: Record<string, Record<string, unknown>>;
    };
    const instances = Object.entries(entry.instances ?? {});
    return {
      label,
      determination: entry.determination.outcome,
      verdict: verdict(entry.determination, label).text,
      instances: new Map(instances.map(([name, o]) => [name, instanceWords(o)])),
      instanceOutcomes: new Map(instances.map(([name, o]) => [name, String(o.outcome)])),
    };
  });
}

/** A claim's outcome, and the rest of it as YAML. */
function claimOf(node: unknown, from: "expect" | "except"): Claim {
  if (!isMap(node)) return { kind: "runs", from, outcome: "(unreadable)", detail: nodeText(node) };
  const outcome = String(node.get("outcome"));
  const rest = node.clone();
  rest.delete("outcome");
  // Its keys a line each, whatever the style it is written in; what is under them as written.
  rest.flow = false;
  return { kind: "runs", from, outcome, detail: rest.items.length === 0 ? "" : nodeText(rest) };
}

function readTest(dir: string, name: string, profiles: readonly PinnedProfile[]): CorpusTest {
  const file = `tests/${name}.yaml`;
  const text = read(dir, file);
  const doc = yamlDoc(text);
  const instance = str(doc, "instance");
  const claims = new Map<string, Claim>();
  const except = doc?.get("except", true);
  for (const p of profiles) {
    if (p.determination !== "solvable") {
      claims.set(p.label, { kind: "no_run", determination: p.verdict });
      continue;
    }
    const io = instance === undefined ? "instantiated" : (p.instanceOutcomes.get(instance) ?? "(no such instance)");
    if (instance !== undefined && io !== "instantiated") {
      claims.set(p.label, { kind: "not_run", instance, instanceOutcome: p.instances.get(instance) ?? io });
      continue;
    }
    const own = isMap(except) ? except.get(p.label, true) : undefined;
    const expect = doc?.get("expect", true);
    if (own !== undefined) claims.set(p.label, claimOf(own, "except"));
    else if (expect !== undefined) claims.set(p.label, claimOf(expect, "expect"));
    else throw new Error(`${dir}/${file}: no expect, though the test runs at ${p.label}`);
  }
  return {
    name,
    label: str(doc, "label") ?? name,
    description: str(doc, "description"),
    invocation: onlyKeys(text, ["instance", "given"]),
    instance,
    claims,
  };
}

/** The tests' names in order: `tests/index.yaml`'s, or else their names' order. */
function testNames(dir: string): string[] {
  const tests = join(dir, "tests");
  if (!existsSync(tests)) return [];
  const names = readdirSync(tests)
    .filter((f) => f.endsWith(".yaml"))
    .map((f) => f.slice(0, -".yaml".length))
    .sort(compareText);
  const index = readOptional(tests, "index.yaml");
  const all = names.filter((n) => n !== "index");
  return index === undefined ? all : readIndex(index, `${dir}/tests/index.yaml`).entries;
}

function readCase(root: string, group: string, name: string): CorpusCase {
  const dir = join(root, group, name);
  const contract = read(dir, "contract.yaml");
  const contractDoc = yamlDoc(contract);
  const compiledText = read(dir, "compiled.yaml");
  const compiled = yamlDoc(compiledText);
  if (compiled === undefined) throw new Error(`${dir}/compiled.yaml: YAML can't read it`);
  const outcome = compiled.get("outcome") === "invalid" ? "invalid" : "valid";
  const readAccepts = yamlDoc(read(dir, "normalized.yaml"))?.get("outcome") !== "invalid";
  const profiles = readProfiles(compiled, `${dir}/compiled.yaml`);
  const problems = compiled.get("problems", true);
  const signature = compiled.get("signature", true);
  return {
    id: `${group}/${name}`,
    group,
    name,
    label: (readAccepts ? str(contractDoc, "label") : undefined) ?? name,
    description: readAccepts ? str(contractDoc, "description") : undefined,
    contract,
    contractBody: readAccepts ? withoutKeys(contract, ["name", "label", "description"]) : contract.trim(),
    instances: readOptional(dir, "instances.yaml")?.trim(),
    tests: testNames(dir).map((t) => readTest(dir, t, profiles)),
    outcome,
    problems: problems === undefined ? undefined : nodeText(problems),
    signature: signature === undefined ? undefined : nodeText(signature),
    profiles,
  };
}

/**
 * Reads the corpus at `root`: each group's `index.yaml`, which must name every folder in it once, its README and its
 * entries in that order, and each case's files. A folder with a `contract.yaml` is a case.
 */
export function loadCorpus(root: string = CORPUS_ROOT): Corpus {
  const cases = new Map<string, CorpusCase>();
  const groups: (CorpusGroup | undefined)[] = [];
  const walk = (path: string[]): CorpusGroup => {
    const dir = join(root, ...path);
    const where = ["conformance", ...path, "index.yaml"].join("/");
    const folders = readdirSync(dir, { withFileTypes: true })
      .filter((e) => e.isDirectory() && !e.name.startsWith("."))
      .map((e) => e.name)
      .sort(compareText);
    const index = readIndex(read(dir, "index.yaml"), where);
    const listed = index.entries;
    const missing = folders.filter((f) => !listed.includes(f));
    const extra = listed.filter((t) => !folders.includes(t));
    if (missing.length > 0 || extra.length > 0) {
      throw new Error(
        `${where} must name each folder once: ${[
          ...missing.map((m) => `${m} is not named`),
          ...extra.map((e) => `${e} is named, but is no folder`),
        ].join("; ")}`,
      );
    }
    // A slot in depth-first order, filled once the group's entries are read.
    const slot = groups.length;
    if (path.length > 0) groups.push(undefined);
    const name = path.join("/");
    const entries: CorpusEntry[] = listed.map((e) => {
      if (!existsSync(join(dir, e, "contract.yaml"))) return { kind: "group", group: walk([...path, e]) };
      const c = readCase(root, name, e);
      cases.set(c.id, c);
      return { kind: "case", case: c };
    });
    const readme = readOptional(dir, "README.md");
    const group: CorpusGroup = {
      name,
      title: index.title ?? (name === "" ? "The corpus" : name),
      readme: readme === undefined ? undefined : readmeBody(readme),
      entries,
      cases: entries.flatMap((e) => (e.kind === "case" ? [e.case] : [])),
    };
    if (path.length > 0) groups[slot] = group;
    return group;
  };
  const rootGroup = walk([]);
  return { root: rootGroup, groups: groups as CorpusGroup[], cases };
}

let cached: Corpus | undefined;

/** The corpus at `conformance/`, read once per build. */
export function corpus(): Corpus {
  cached ??= loadCorpus();
  return cached;
}
