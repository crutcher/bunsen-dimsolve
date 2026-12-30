// The corpus's cases, each a folder of files under conformance/, read into the bundle as text: the examples of the
// site's pages, named by their paths. The folders are read by the TypeScript CLI's corpus layout
// (@caliper-contracts/layout), the same as its conformance runner's.
import type { CaseFolder } from "@caliper-contracts/layout";
import { parse } from "yaml";

const files = import.meta.glob("../../../conformance/**/*.yaml", {
  query: "?raw",
  import: "default",
  eager: true,
}) as Record<string, string>;

const PREFIX = "../../../conformance/";

/** The case at `id`, its path in the corpus, such as `levels/l0/conv_forward`, with its files by their paths within it. */
export function corpusCase(id: string): CaseFolder {
  const own = new Map<string, string>();
  for (const [path, text] of Object.entries(files)) {
    if (path.startsWith(`${PREFIX}${id}/`)) own.set(path.slice(PREFIX.length + id.length + 1), text);
  }
  if (!own.has("contract.yaml")) throw new Error(`no corpus case ${id}: conformance/${id}/contract.yaml`);
  const parts = id.split("/");
  return { groups: parts.slice(0, -1), name: parts.at(-1) as string, id, files: own };
}

/** A group's `index.yaml`, read: its title and its entries' names, in order. */
function indexOf(path: string): { title: string; entries: string[] } {
  const text = files[`${PREFIX}${path === "" ? "" : `${path}/`}index.yaml`];
  const doc = text === undefined ? undefined : (parse(text) as { title?: unknown; entries?: unknown } | null);
  const entries = Array.isArray(doc?.entries) ? doc.entries.filter((e): e is string => typeof e === "string") : [];
  return { title: typeof doc?.title === "string" ? doc.title : path, entries };
}

/** A group with cases directly in it, for the playground's selector: its path, its title, and its cases' ids. */
export interface CaseGroup {
  readonly path: string;
  readonly title: string;
  readonly cases: readonly string[];
}

/** Every group that has cases directly in it, depth first, in the indexes' order, each with its cases in order. */
export function caseGroups(): CaseGroup[] {
  const out: CaseGroup[] = [];
  const walk = (path: string): void => {
    const { title, entries } = indexOf(path);
    const at = (e: string) => (path === "" ? e : `${path}/${e}`);
    const cases = entries.filter((e) => `${PREFIX}${at(e)}/contract.yaml` in files).map(at);
    if (cases.length > 0) out.push({ path, title, cases });
    for (const e of entries) if (!(`${PREFIX}${at(e)}/contract.yaml` in files)) walk(at(e));
  };
  walk("");
  return out;
}

/** The case's level, from its `compiled.yaml`: a profile's label, or `never`; `undefined` for an invalid case. */
export function caseLevel(id: string): string | undefined {
  const text = files[`${PREFIX}${id}/compiled.yaml`];
  return text === undefined ? undefined : /^level: (\S+)$/m.exec(text)?.[1];
}
