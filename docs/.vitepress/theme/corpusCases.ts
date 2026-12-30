// The corpus's cases, each a folder of files under conformance/, read into the bundle as text: the examples of the
// site's pages, named by their paths. The folders are read by the TypeScript CLI's corpus layout
// (@caliper-contracts/layout), the same as its conformance runner's.
import type { CaseFolder } from "@caliper-contracts/layout";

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
