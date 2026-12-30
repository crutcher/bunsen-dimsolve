#!/usr/bin/env node
/**
 * The caliper command line.
 *
 * - `caliper run CASE [LABEL]`: runs a case at a profile (by its label, default this implementation's, `L5-latent`),
 *   and prints its result as YAML.
 * - `caliper read CASE`: prints the case's tree, read's output (spec/format.md, The tree).
 * - `caliper resolve CASE`: prints the case's system, resolve's output. A case that read has problems with has
 *   none: the command says so, and exits 1.
 * - `caliper conformance DIR [SEL]... [--only KIND]... [--format text|yaml]`: checks the conformance corpus under
 *   `DIR`, by stages (check.ts), or the cases and parts the selectors name (select.ts); prints each difference, or
 *   only those of the kinds named; and exits nonzero on any difference or malformed corpus.
 *
 * A CASE is a case document's file, or a case's folder in the corpus's layout, whose files give its case document
 * (layout.ts). `run` and `conformance` take a target config (strategy.ts in `@caliper-contracts/core`):
 * `--strategies LIST`, the strategies' names, in order, joined by `,` (`reference`, `factored`, `fast-reject`;
 * default `reference`), and `--select first|all` (default `first`). A result is the same under each.
 *
 * @module
 */
import { readFileSync, realpathSync, statSync } from "node:fs";
import { basename } from "node:path";
import { fileURLToPath } from "node:url";
import {
  type Guarantees,
  IMPLEMENTED,
  type Profile,
  parseProfileLabel,
  profileLabel,
  type ReadOutcome,
  readCase,
  readCaseNode,
  readStageData,
  resolveCase,
  resolveStageData,
  runRead,
  type Select,
  type TargetConfig,
  targetConfig,
  withinProfile,
  writeYaml,
} from "@caliper-contracts/core";
import { checkCorpus, checkPassed, isKind, KINDS, type Kind } from "./check.js";
import { loadCaseFolder, loadCorpus } from "./corpus.js";
import { assembleDocument } from "./layout.js";
import { formatText, formatYaml } from "./report.js";
import { parseSelector, type Selector } from "./select.js";

const USAGE = [
  "usage: caliper run CASE [LABEL] [TARGET] | caliper read CASE | caliper resolve CASE",
  "       | caliper conformance DIR [SEL]... [--only KIND]... [--format text|yaml] [TARGET]",
  "CASE: a case document's file, or a case's folder",
  "TARGET: [--strategies reference,factored,fast-reject] [--select first|all]",
  `KIND: ${KINDS.join(", ")}`,
].join("\n");

/**
 * The guarantees this implementation makes: its reports, its pruned template, and its tree, system and reference
 * determination are the reference's, and its resolve and determine run from the stage files, loaded.
 */
export const GUARANTEES: Guarantees = { diagnostics: true, pruning: true, stages: true };

/**
 * Reads a profile label, `L2` or `L5-latent`, or gives `undefined`.
 *
 * @example
 * ```ts
 * parseLabel("L5-latent"); // { level: "L5", extensions: ["latent"] }
 * ```
 */
export function parseLabel(label: string): Profile | undefined {
  return parseProfileLabel(label);
}

/** Reads a CASE: a case document's file, or a case's folder, whose files give the case document. */
function readCaseAt(path: string): ReadOutcome {
  if (statSync(path).isDirectory()) return readCaseNode(assembleDocument(loadCaseFolder(path)));
  return readCase(readFileSync(path, "utf8"));
}

/** The options of `conformance`, after its directory: the selectors, the kinds to report, and the format. */
export interface ConformanceArgs {
  /** The selectors, in order. */
  readonly selectors: Selector[];
  /** The kinds named by `--only`: none reports every kind. */
  readonly only: Kind[];
  /** The report's format. */
  readonly format: "text" | "yaml";
}

/**
 * Reads `conformance`'s words after its directory: selectors, `--only KIND`, repeated, and `--format text|yaml`, at
 * most once; or why they are wrong.
 *
 * @example
 * ```ts
 * parseConformanceArgs(["l2/*", "--only", "compiled", "--format", "yaml"]);
 * // { selectors: [l2/*], only: ["compiled"], format: "yaml" }
 * parseConformanceArgs(["--only", "witness"]); // "--only takes a kind: index, normalized, …"
 * ```
 */
export function parseConformanceArgs(words: readonly string[]): ConformanceArgs | string {
  const selectors: Selector[] = [];
  const only: Kind[] = [];
  let format: "text" | "yaml" | undefined;
  for (let i = 0; i < words.length; i++) {
    const w = words[i] as string;
    if (w === "--only" || w === "--format") {
      const v = words[++i];
      if (v === undefined) return `${w} takes a value`;
      if (w === "--only") {
        if (!isKind(v)) return `--only takes a kind: ${KINDS.join(", ")}; not '${v}'`;
        only.push(v);
      } else {
        if (format !== undefined) return "--format is given twice";
        if (v !== "text" && v !== "yaml") return `--format takes text or yaml, not '${v}'`;
        format = v;
      }
      continue;
    }
    if (w.startsWith("--")) return `'${w}' is not an option of conformance`;
    const s = parseSelector(w);
    if (typeof s === "string") return s;
    selectors.push(s);
  }
  return { selectors, only, format: format ?? "text" };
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
 * stageFile("Read", "../conformance/levels/l0/rounds", { outcome: "invalid", problems: [] });
 * // "# Read's output for rounds.\noutcome: invalid\nproblems: []\n"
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
    out(writeYaml(runRead(readCaseAt(target), profile, config)));
    return 0;
  }
  if (command === "read" && target !== undefined && words.length === 2) {
    out(stageFile("Read", target, readStageData(readCaseAt(target))));
    return 0;
  }
  if (command === "resolve" && target !== undefined && words.length === 2) {
    const read = readCaseAt(target);
    if (!read.ok) {
      err(`read has problems with ${target}, so it has no resolve stage: see \`caliper read\`\n`);
      return 1;
    }
    out(stageFile("Resolve", target, resolveStageData(resolveCase(read.tree))));
    return 0;
  }
  if (command === "conformance" && target !== undefined) {
    const options = parseConformanceArgs(words.slice(2));
    if (typeof options === "string") {
      err(`${options}\n${USAGE}\n`);
      return 2;
    }
    const check = checkCorpus(loadCorpus(target), {
      implemented: IMPLEMENTED,
      guarantees,
      target: config,
      selectors: options.selectors,
      only: options.only,
    });
    if (check.unmatched.length > 0) {
      err(`no case matches ${check.unmatched.map((s) => `'${s}'`).join(", ")}\n`);
      return 2;
    }
    out(options.format === "yaml" ? formatYaml(check) : formatText(check));
    return checkPassed(check) ? 0 : 1;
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
