#!/usr/bin/env node
/**
 * The dimsolve command line.
 *
 * - `dimsolve run CASE [LABEL]`: runs a case at a profile (by its label, default `L0`), and prints its result as
 *   YAML.
 * - `dimsolve conformance DIR`: runs the conformance corpus under `DIR`, prints a report, and exits nonzero when a
 *   result fails or the corpus is malformed.
 *
 * @module
 */
import { readFileSync, realpathSync } from "node:fs";
import { fileURLToPath } from "node:url";
import {
  type Extension,
  formatCorpusReport,
  IMPLEMENTED,
  isExtension,
  isLevel,
  type Profile,
  profileLabel,
  runCase,
  runCorpus,
  withinProfile,
  writeYaml,
} from "@dimsolve/core";
import { loadCorpus } from "./corpus.js";

const USAGE = "usage: dimsolve run CASE [LABEL] | dimsolve conformance DIR";

/** The guarantees this implementation makes: its reports and its pruned template are the reference's. */
export const GUARANTEES = { diagnostics: true, pruning: true } as const;

/** Reads a profile label, `L2` or `L5-latent`, or gives `undefined`. */
export function parseLabel(label: string): Profile | undefined {
  const [level, ...rest] = label.split("-");
  if (level === undefined || !isLevel(level) || !rest.every(isExtension)) return undefined;
  const p: Profile = { level, extensions: rest as Extension[] };
  return profileLabel(p) === label ? p : undefined;
}

/** Runs the command line on its arguments, writing to `out` and `err`, and gives the exit code. */
export function main(args: readonly string[], out: (s: string) => void, err: (s: string) => void): number {
  const [command, target, label] = args;
  if (command === "run" && target !== undefined && args.length <= 3) {
    const profile = parseLabel(label ?? "L0");
    if (profile === undefined) {
      err(`'${label}' is not a profile label\n`);
      return 2;
    }
    if (!withinProfile(profile, IMPLEMENTED)) {
      err(`the profile ${label} is beyond this implementation's, ${profileLabel(IMPLEMENTED)}\n`);
      return 2;
    }
    out(writeYaml(runCase(readFileSync(target, "utf8"), profile)));
    return 0;
  }
  if (command === "conformance" && target !== undefined && args.length === 2) {
    const report = runCorpus(loadCorpus(target), IMPLEMENTED, GUARANTEES);
    out(formatCorpusReport(report));
    return report.counts.failed === 0 && report.counts.malformed === 0 ? 0 : 1;
  }
  err(`${USAGE}\n`);
  return 2;
}

if (process.argv[1] !== undefined && realpathSync(process.argv[1]) === fileURLToPath(import.meta.url)) {
  process.exitCode = main(
    process.argv.slice(2),
    (s) => process.stdout.write(s),
    (s) => process.stderr.write(s),
  );
}
