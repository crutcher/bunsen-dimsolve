/**
 * Reading a conformance corpus, or one case's folder, from disk, for the runner (check.ts) and the layout
 * (layout.ts), which read files in memory.
 *
 * @module
 */
import { readdirSync, readFileSync } from "node:fs";
import { join, relative, sep } from "node:path";
import type { CorpusFile } from "./layout.js";

/**
 * Every file under `dir`, with its path relative to `dir`, `/` between directories.
 *
 * @example
 * ```ts
 * loadCorpus("../conformance").find((f) => f.path === "levels/l0/rounds/contract.yaml");
 * ```
 */
export function loadCorpus(dir: string): CorpusFile[] {
  const entries = readdirSync(dir, { recursive: true, withFileTypes: true });
  return entries
    .filter((e) => e.isFile())
    .map((e) => {
      const full = join(e.parentPath, e.name);
      return { path: relative(dir, full).split(sep).join("/"), text: readFileSync(full, "utf8") };
    });
}

/**
 * Every file of a case's folder, by its path within the folder, as layout.ts reads a case.
 *
 * @example
 * ```ts
 * loadCaseFolder("../conformance/levels/l0/ground").get("contract.yaml"); // "name: ground\n…"
 * ```
 */
export function loadCaseFolder(dir: string): Map<string, string> {
  return new Map(loadCorpus(dir).map((f) => [f.path, f.text]));
}
