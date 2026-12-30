#!/usr/bin/env node
/**
 * The caliper command line.
 *
 * - `caliper run CASE [LABEL]`: runs a case at a profile (by its label, default this implementation's, `L5-latent`),
 *   and prints its result as YAML.
 * - `caliper read CASE`: prints the case's tree file, read's output (spec/format.md, Stage files).
 * - `caliper resolve CASE`: prints the case's system file, resolve's output. A case that read has problems with
 *   has none: the command says so, and exits 1.
 * - `caliper conformance DIR`: runs the conformance corpus under `DIR`, by stages, prints a report, and exits
 *   nonzero when a result or a stage file fails, or the corpus is malformed.
 *
 * `run` and `conformance` take a target config (strategy.ts in `@caliper-contracts/core`): `--strategies LIST`, the
 * strategies' names, in order, joined by `,` (`reference`, `factored`, `fast-reject`; default `reference`), and
 * `--select first|all` (default `first`). A result is the same under each.
 *
 * @module
 */
import { readFileSync, realpathSync } from "node:fs";
import { basename } from "node:path";
import { fileURLToPath } from "node:url";
import {
  type Extension,
  formatCorpusReport,
  type Guarantees,
  IMPLEMENTED,
  isExtension,
  isLevel,
  type Profile,
  profileLabel,
  readCase,
  readStageData,
  resolveCase,
  resolveStageData,
  runCase,
  runCorpus,
  type Select,
  type TargetConfig,
  targetConfig,
  withinProfile,
  writeYaml,
} from "@caliper-contracts/core";
import { loadCorpus } from "./corpus.js";

const USAGE = [
  "usage: caliper run CASE [LABEL] [TARGET] | caliper read CASE | caliper resolve CASE",
  "       | caliper conformance DIR [TARGET]",
  "TARGET: [--strategies reference,factored,fast-reject] [--select first|all]",
].join("\n");

/**
 * The guarantees this implementation makes: its reports, its pruned template, and its tree, system and reference
 * determination are the reference's, and its resolve and determine run from the stage files, loaded.
 */
export const GUARANTEES: Guarantees = { diagnostics: true, pruning: true, stages: true };

/** Reads a profile label, `L2` or `L5-latent`, or gives `undefined`. */
export function parseLabel(label: string): Profile | undefined {
  const [level, ...rest] = label.split("-");
  if (level === undefined || !isLevel(level) || !rest.every(isExtension)) return undefined;
  const p: Profile = { level, extensions: rest as Extension[] };
  return profileLabel(p) === label ? p : undefined;
}

/**
 * Splits a command line's words from its target options, `--strategies LIST` and `--select first|all`, each at most
 * once, anywhere after the command: the words, and the target config, or why the options are wrong. `targeted` is
 * whether either option was given.
 *
 * @example
 * ```ts
 * parseTarget(["conformance", "dir", "--strategies", "factored,reference", "--select", "all"]);
 * // { words: ["conformance", "dir"], target: { strategies: [factored, reference], select: "all" }, targeted: true }
 * parseTarget(["run", "--select", "some"]); // "--select takes first or all, not 'some'"
 * ```
 */
export function parseTarget(
  args: readonly string[],
): { words: string[]; target: TargetConfig; targeted: boolean } | string {
  const words: string[] = [];
  let names: string[] | undefined;
  let select: Select | undefined;
  for (let i = 0; i < args.length; i++) {
    const a = args[i] as string;
    if (a !== "--strategies" && a !== "--select") {
      words.push(a);
      continue;
    }
    const v = args[++i];
    if (v === undefined) return `${a} takes a value`;
    if (a === "--strategies") {
      if (names !== undefined) return "--strategies is given twice";
      names = v.split(",");
    } else {
      if (select !== undefined) return "--select is given twice";
      if (v !== "first" && v !== "all") return `--select takes first or all, not '${v}'`;
      select = v;
    }
  }
  const target = targetConfig(names ?? ["reference"], select ?? "first");
  if (typeof target === "string") return target;
  return { words, target, targeted: names !== undefined || select !== undefined };
}

/**
 * A stage file's text: a comment naming its case, then the file's YAML.
 *
 * @example
 * ```ts
 * stageFile("Read", "l0/rounds.yaml", { outcome: "invalid", problems: [] });
 * // "# Read's output for rounds.yaml.\noutcome: invalid\nproblems: []\n"
 * ```
 */
export function stageFile(stage: "Read" | "Resolve", casePath: string, data: Parameters<typeof writeYaml>[0]): string {
  return `# ${stage}'s output for ${basename(casePath)}.\n${writeYaml(data)}`;
}

/** Runs the command line on its arguments, writing to `out` and `err`, and gives the exit code. */
export function main(
  args: readonly string[],
  out: (s: string) => void,
  err: (s: string) => void,
  guarantees: Guarantees = GUARANTEES,
): number {
  const parsed = parseTarget(args);
  if (typeof parsed === "string") {
    err(`${parsed}\n${USAGE}\n`);
    return 2;
  }
  const { words, target: config, targeted } = parsed;
  const [command, target, label] = words;
  if (targeted && command !== "run" && command !== "conformance") {
    err(`${USAGE}\n`);
    return 2;
  }
  if (command === "run" && target !== undefined && words.length <= 3) {
    const profile = parseLabel(label ?? profileLabel(IMPLEMENTED));
    if (profile === undefined) {
      err(`'${label}' is not a profile label\n`);
      return 2;
    }
    if (!withinProfile(profile, IMPLEMENTED)) {
      err(`the profile ${label} is beyond this implementation's, ${profileLabel(IMPLEMENTED)}\n`);
      return 2;
    }
    out(writeYaml(runCase(readFileSync(target, "utf8"), profile, config)));
    return 0;
  }
  if (command === "read" && target !== undefined && words.length === 2) {
    out(stageFile("Read", target, readStageData(readCase(readFileSync(target, "utf8")))));
    return 0;
  }
  if (command === "resolve" && target !== undefined && words.length === 2) {
    const read = readCase(readFileSync(target, "utf8"));
    if (!read.ok) {
      err(`read has problems with ${target}, so it has no resolve stage: see \`caliper read\`\n`);
      return 1;
    }
    out(stageFile("Resolve", target, resolveStageData(resolveCase(read.tree))));
    return 0;
  }
  if (command === "conformance" && target !== undefined && words.length === 2) {
    const report = runCorpus(loadCorpus(target), IMPLEMENTED, guarantees, config);
    out(formatCorpusReport(report));
    const c = report.counts;
    return c.failed === 0 && c.malformed === 0 && c.stagesFailed === 0 ? 0 : 1;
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
