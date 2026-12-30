// The corpus's docs cases, conformance/docs/<name>/, each a folder of files, read into the bundle as text: the
// examples of the Writing Contracts pages. The folders are read by the TypeScript CLI's corpus layout
// (@caliper-contracts/layout), the same as its conformance runner's.
import type { CaseFolder } from "@caliper-contracts/layout";

const files = import.meta.glob("../../../conformance/docs/*/**/*", {
  query: "?raw",
  import: "default",
  eager: true,
}) as Record<string, string>;

const PREFIX = "../../../conformance/docs/";

/** The docs case `name`'s folder, `conformance/docs/<name>/`, with its files by their paths within it. */
export function docsCase(name: string): CaseFolder {
  const own = new Map<string, string>();
  for (const [path, text] of Object.entries(files)) {
    if (path.startsWith(`${PREFIX}${name}/`)) own.set(path.slice(PREFIX.length + name.length + 1), text);
  }
  if (!own.has("contract.yaml")) throw new Error(`no corpus case docs/${name}: conformance/docs/${name}/contract.yaml`);
  return { groups: ["docs"], name, id: `docs/${name}`, files: own };
}
