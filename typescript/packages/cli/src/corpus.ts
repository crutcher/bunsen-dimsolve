/**
 * Reading a conformance corpus from disk, for the runner in `@caliper-contracts/core`.
 *
 * @module
 */
import { readdirSync, readFileSync } from "node:fs";
import { join, relative, sep } from "node:path";
import type { CorpusFile } from "@caliper-contracts/core";

/**
 * Every file under `dir`, with its path relative to `dir`, `/` between directories.
 *
 * @example
 * ```ts
 * loadCorpus("../conformance-v1").find((f) => f.path === "l0/rounds.yaml");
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
