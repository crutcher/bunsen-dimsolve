/**
 * A case's result (spec/format.md, Results): every stage run in turn on a case's text, and the result document
 * written as data and as YAML.
 *
 * {@link runCase} is the whole pipeline: read, resolve, compile for a target config (strategy.ts), instantiate each
 * instance, invoke each invocation. An instance with problems of its own is `invalid`, and is not instantiated; an
 * invocation of an instance that is not instantiated is `not_run`. A result is the same under every target config: each invocation runs its
 * instance's first section, and a bare rejection is run again through the reference strategy (invoke.ts), so every
 * rejection written has the reference report. {@link runResolved} is the part from determine on, which runs on a resolved case however it was
 * made: resolved from the case, or loaded from its system file (systemfile.ts). {@link ResultData} is the document
 * as plain data, which {@link writeYaml} writes in the result's YAML
 * form and the runner compares with an expected result (compare.ts).
 *
 * @module
 */
import type { Determination, DeterminedCase } from "./determine.js";
import { isVariableKey, unknownOf } from "./divisions.js";
import { type InstanceOutcome, instantiate } from "./instantiate.js";
import { type InvocationOutcome, invoke } from "./invoke.js";
import type { Membership } from "./membership.js";
import type { StageProblem } from "./problems.js";
import type { Profile } from "./profile.js";
import { Rat } from "./rational.js";
import { type ReadOutcome, readCase } from "./read.js";
import { type ResolvedCase, resolveCase } from "./resolve.js";
import { DEFAULT_TARGET, type TargetConfig } from "./strategy.js";
import { isOperator } from "./syntax.js";
import { relData } from "./system.js";
import { compile, type DeterminacyItem, type TemplateItem } from "./template.js";
import { MAX_INTEGER, type YNode } from "./yaml.js";

/**
 * A YAML value kept as a case writes it: the tree file's instance with problems (tree.ts), written back so that
 * reading it finds the same problems. It is written with each scalar of the kind it was read as, a quoted string
 * quoted, and it compares as the data a file that holds it reads as (compare.ts).
 *
 * @example
 * ```ts
 * writeYaml({ i: new Written({ kind: "map", entries: [{ key: { kind: "str", value: "k" }, text: "k", value: { kind: "str", value: "4" } }] }) });
 * // 'i: {k: "4"}\n'
 * ```
 */
export class Written {
  /** The value, as read. */
  readonly node: YNode;

  /** Keeps a YAML value as written. */
  constructor(node: YNode) {
    this.node = node;
  }
}

/**
 * A result document's data: words and paths as strings, numbers as rationals, lists and maps in order, and a value
 * a case writes kept as written ({@link Written}).
 */
export type ResultData = string | boolean | Rat | Written | readonly ResultData[] | ResultMap;

/** A map of result data, its keys in the order written. */
export interface ResultMap {
  readonly [key: string]: ResultData;
}

function membershipData(m: Membership): ResultMap {
  return { ...m.data() };
}

function problemsData(problems: readonly StageProblem[]): ResultData[] {
  return problems.map((p) => ({ at: p.at, code: p.code }));
}

function itemData(i: TemplateItem): ResultMap {
  const r = i.requirement;
  return {
    at: r.at,
    membership: membershipData(r.membership),
    ...(r.guards.length > 0 ? { when: r.guards.map(relData) } : {}),
    ...(i.pruned ? { pruned: true } : {}),
  };
}

function determinacyData(i: DeterminacyItem): ResultMap {
  if (i.kind === "requirement") return itemData(i);
  // A block condition's variables hold no quotient or remainder (spec/levels.md, L3: Results).
  return {
    block: i.block.equations.map((e) => e.at),
    variables: i.block.unknowns.filter(isVariableKey),
    ...(i.block.when.length > 0 ? { when: i.block.when.map(relData) } : {}),
  };
}

/** An unknown as a result names it: a variable by its name, a quotient or a remainder as `{quotient: P}`. */
function unknownData(key: string): ResultData {
  const u = unknownOf(key);
  return u.kind === "variable" ? u.name : { [u.part]: u.division };
}

function caseData(c: DeterminedCase): ResultMap {
  return {
    // A case's guards are written only when it has some (L4): none is true of constants.
    ...(c.guards.length > 0 ? { when: c.guards.map((g) => relData(g.rel)) } : {}),
    bindings: c.bindings.map((b) => ({
      unknown: unknownData(b.unknown),
      at: b.at,
      round: Rat.of(BigInt(b.round)),
    })),
    ...(c.blocks.length > 0
      ? {
          blocks: c.blocks.map((b) => ({
            block: b.equations.map((e) => e.at),
            unknowns: b.unknowns.map(unknownData),
            round: Rat.of(BigInt(b.round)),
          })),
        }
      : {}),
    // With `latent`, each node sealed: a sym by its name, a term as `{term: P}`.
    ...(c.sealed.length > 0
      ? {
          sealed: c.sealed.map((s) => ({
            node: s.node.kind === "sym" ? s.node.name : { term: s.node.at },
            at: s.at,
            round: Rat.of(BigInt(s.round)),
          })),
        }
      : {}),
    checks: [...c.checks],
  };
}

function determinationData(d: Determination): ResultMap {
  switch (d.outcome) {
    case "solvable":
      return { outcome: "solvable", cases: d.reference.cases.map(caseData) };
    case "undetermined":
      return { outcome: "undetermined", free: [...d.free] };
    case "beyond_profile":
      return {
        outcome: "beyond_profile",
        needs: { level: d.needs.level, extensions: [...d.needs.extensions] },
        ...(d.at === undefined ? {} : { at: d.at }),
      };
  }
}

function instanceData(o: InstanceOutcome): ResultMap {
  switch (o.outcome) {
    case "instantiated":
      return { outcome: "instantiated" };
    case "invalid":
      return { outcome: "invalid", problems: problemsData(o.problems) };
    case "refused":
      switch (o.check) {
        case "membership":
          return { outcome: "refused", check: "membership", at: o.at, value: o.value };
        case "vacuous":
          return o.at === undefined
            ? { outcome: "refused", check: "vacuous" }
            : { outcome: "refused", check: "vacuous", at: o.at };
        default:
          return { outcome: "refused", check: o.check, at: o.at };
      }
    case "unsolvable":
      return { outcome: "unsolvable", free: [...o.free] };
  }
}

function invocationData(o: InvocationOutcome | undefined): ResultMap {
  if (o === undefined) return { outcome: "not_run" };
  if (o.outcome === "rejected") {
    return {
      outcome: "rejected",
      failures: o.failures.map((f) => ({
        check: f.check,
        at: f.at,
        ...(f.value === undefined ? {} : { value: f.value }),
      })),
      // With a `cases` failure, and only then: what the call fixes (spec/levels.md, L4).
      ...(o.cases === undefined
        ? {}
        : { forced: Object.fromEntries(o.cases.forced), inadmissible: [...o.cases.inadmissible] }),
    };
  }
  const shapes: Record<string, ResultData> = {};
  for (const [name, dims] of o.solution.shapes) shapes[name] = [...dims];
  return { outcome: "accepted", witness: Object.fromEntries(o.solution.witness), shapes };
}

/**
 * Runs every stage on a case's text at a profile within this implementation's, for a target config, by default the
 * reference strategy alone, and gives its result document.
 *
 * @example
 * ```ts
 * const r = runCase("contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}\ninvocations: {i: {shapes: {x: [3]}}}", {
 *   level: "L0",
 *   extensions: [],
 * });
 * // { profile: …, outcome: "valid", …, invocations: { i: { outcome: "accepted", witness: { b: 3 }, … } } }
 * ```
 */
export function runCase(text: string, profile: Profile, target: TargetConfig = DEFAULT_TARGET): ResultMap {
  return runRead(readCase(text), profile, target);
}

/**
 * Runs every stage after read on what read gave, at a profile within this implementation's, for a target config:
 * the result of an invalid case, read's problems, or else the result {@link runCase} gives. A case document read
 * from parts ({@link readCaseNode}) runs so.
 *
 * @example
 * ```ts
 * runRead(readCaseNode({ message: "not YAML" }), { level: "L0", extensions: [] }).problems;
 * // [{ at: "$case", code: "yaml" }]
 * ```
 */
export function runRead(read: ReadOutcome, profile: Profile, target: TargetConfig = DEFAULT_TARGET): ResultMap {
  if (!read.ok) return invalidResult(read.problems, profile);
  const resolved = resolveCase(read.tree);
  if (!resolved.ok) return invalidResult(resolved.problems, profile);
  return runResolved(resolved.resolved, profile, target);
}

function profileData(profile: Profile): ResultMap {
  return { level: profile.level, extensions: [...profile.extensions] };
}

/**
 * The result of an invalid case at a profile: its problems, read's or else resolve's.
 *
 * @example
 * ```ts
 * invalidResult([{ at: "$case", code: "yaml" }], { level: "L0", extensions: [] });
 * // { profile: { level: "L0", extensions: [] }, outcome: "invalid", problems: [{ at: "$case", code: "yaml" }] }
 * ```
 */
export function invalidResult(problems: readonly StageProblem[], profile: Profile): ResultMap {
  return { profile: profileData(profile), outcome: "invalid", problems: problemsData(problems) };
}

/**
 * Runs determine and every stage after it on a resolved case, at a profile within this implementation's, for a
 * target config, by default the reference strategy alone, and gives its result document.
 *
 * @example
 * ```ts
 * runResolved(resolvedCase(text), { level: "L0", extensions: [] }).determination;
 * // { outcome: "solvable", cases: [{ bindings: [{ unknown: "b", at: "accepts.x[0]", round: 0 }], checks: [] }] }
 * ```
 */
export function runResolved(r: ResolvedCase, profile: Profile, target: TargetConfig = DEFAULT_TARGET): ResultMap {
  const head = { profile: profileData(profile) };
  const t = compile(r, profile, target);

  const params: Record<string, ResultData> = {};
  for (const p of t.signature.params) params[p.name] = membershipData(p.membership);
  const template: Record<string, ResultData> = { implied: t.template.implied.map(itemData) };
  if (t.template.determinacy !== undefined) template.determinacy = t.template.determinacy.map(determinacyData);
  template.call = t.template.call.map(itemData);

  const out: Record<string, ResultData> = {
    ...head,
    outcome: "valid",
    signature: { params, rules: [...t.signature.rules], requires: [...t.signature.requires] },
    determination: determinationData(t.determination),
    template,
  };

  // Each instance's outcome: an instance with problems of its own is invalid, and is not instantiated. A case with
  // no parameters has one implicit instance, which no result names.
  const instances = new Map<string | undefined, InstanceOutcome>();
  for (const i of r.instances ?? []) {
    if (i.kind === "invalid") {
      instances.set(i.name, { outcome: "invalid", problems: i.problems });
      continue;
    }
    const values = new Map([...i.values].map(([k, v]) => [k, v.value]));
    instances.set(i.name, instantiate(t, values));
  }
  if (r.instances === undefined) instances.set(undefined, instantiate(t, new Map()));
  if (r.instances !== undefined) {
    const data: Record<string, ResultData> = {};
    for (const i of r.instances) data[i.name] = instanceData(instances.get(i.name) as InstanceOutcome);
    out.instances = data;
  }

  // A case with no invocations asks only the static questions: its result has no `invocations`.
  if (t.determination.outcome === "solvable" && r.invocations.length > 0) {
    const data: Record<string, ResultData> = {};
    for (const inv of r.invocations) {
      const inst = instances.get(inv.instance);
      const shapes = new Map([...inv.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)]));
      data[inv.name] = invocationData(inst?.outcome === "instantiated" ? invoke(inst.instance, shapes) : undefined);
    }
    out.invocations = data;
  }
  return out;
}

/** The YAML words that a reader may take for something other than a string. */
const SPECIAL = /^(true|false|null|yes|no|on|off|y|n|~)$/i;

function scalar(v: string | boolean | Rat): string {
  if (typeof v === "boolean") return String(v);
  if (v instanceof Rat) {
    const plain = v.isInteger() && v.num <= MAX_INTEGER && v.num >= -MAX_INTEGER;
    return plain ? v.toString() : `"${v.toString()}"`;
  }
  if (/^[A-Za-z_$][A-Za-z0-9_.$/]*$/.test(v) && !SPECIAL.test(v)) return v;
  return quoted(v);
}

/**
 * Characters a double-quoted YAML string escapes beyond JSON's own escapes: those a YAML 1.1 reader takes for a line
 * break (U+0085, U+2028, U+2029), the byte order mark, and the noncharacters U+FFFE and U+FFFF, which YAML does not
 * print. JSON escapes every control character, and a lone surrogate.
 */
const UNSAFE_IN_QUOTES = /[\u0085\u2028\u2029\ufeff\ufffe\uffff]/g;

/** A string as a double-quoted YAML scalar: JSON's escapes, each a YAML escape too, and {@link UNSAFE_IN_QUOTES}. */
function quoted(v: string): string {
  return JSON.stringify(v).replace(
    UNSAFE_IN_QUOTES,
    (c) => `\\u${(c.codePointAt(0) as number).toString(16).padStart(4, "0")}`,
  );
}

/**
 * The characters a literal block scalar may hold here: the line feed and the printable characters, apart from those
 * {@link UNSAFE_IN_QUOTES} names; no other control character, and no lone surrogate.
 */
const LITERAL_TEXT =
  /^(?:[\n\u0020-\u007e\u00a0-\u2027\u202a-\ud7ff\ue000-\ufefe\uff00-\ufffd]|[\ud800-\udbff][\udc00-\udfff])*$/;

/**
 * A string over several lines as a literal block scalar, its indicator then its lines, or `undefined` where a literal
 * block would not read back as the same string: a character it can't hold, no line with text, or a first line with
 * text that starts with a space, which would set the block's indentation. Its chomping indicator keeps exactly the
 * trailing line feeds: `|-` none, `|` one, `|+` more. An empty line is written empty, with no indentation.
 */
function literal(v: string, indent: string): string[] | undefined {
  if (!v.includes("\n") || !LITERAL_TEXT.test(v)) return undefined;
  const lines = v.split("\n");
  const first = lines.find((l) => l !== "");
  if (first === undefined || first.startsWith(" ")) return undefined;
  const trailing = v.length - v.replace(/\n+$/, "").length;
  if (trailing > 0) lines.pop();
  const chomp = trailing === 0 ? "-" : trailing === 1 ? "" : "+";
  return [`|${chomp}`, ...lines.map((l) => (l === "" ? "" : `${indent}${l}`))];
}

function isScalar(d: ResultData): d is string | boolean | Rat {
  return typeof d === "string" || typeof d === "boolean" || d instanceof Rat;
}

/**
 * A YAML value as written, in flow style: each scalar of the kind it was read as, an integer in decimal, a float
 * and a key that is not a string as their source text, and a string quoted wherever YAML would read it as
 * something else.
 */
function writtenFlow(n: YNode): string {
  switch (n.kind) {
    case "null":
      return "null";
    case "bool":
      return String(n.value);
    case "int":
      return n.value.toString();
    case "float":
      return n.text;
    case "str":
      return scalar(n.value);
    case "seq":
      return `[${n.items.map(writtenFlow).join(", ")}]`;
    case "map":
      return `{${n.entries.map((e) => `${e.key.kind === "str" ? scalar(e.text) : e.text}: ${writtenFlow(e.value)}`).join(", ")}}`;
  }
}

/** Whether data is an expression's term: a list headed by an operator or a relation, written in flow style alone. */
function isTerm(d: ResultData): boolean {
  return Array.isArray(d) && typeof d[0] === "string" && isOperator(d[0]);
}

function flow(d: ResultData): string {
  if (isScalar(d)) return scalar(d);
  if (d instanceof Written) return writtenFlow(d.node);
  if (Array.isArray(d)) return `[${d.map(flow).join(", ")}]`;
  return `{${Object.entries(d)
    .map(([k, v]) => `${scalar(k)}: ${flow(v)}`)
    .join(", ")}}`;
}

/** Whether data holds a string that block style writes as a literal block scalar: such data is never in flow style. */
function holdsLiteral(d: ResultData): boolean {
  if (typeof d === "string") return literal(d, "") !== undefined;
  if (isScalar(d) || d instanceof Written || isTerm(d)) return false;
  return Object.values(d).some(holdsLiteral);
}

function block(d: ResultData, indent: string, out: string[]): void {
  if (isScalar(d)) return;
  const entries: [string | undefined, ResultData][] = Array.isArray(d)
    ? d.map((v) => [undefined, v])
    : Object.entries(d as ResultMap);
  for (const [k, v] of entries) {
    const lead = k === undefined ? `${indent}- ` : `${indent}${scalar(k)}: `;
    const lines = typeof v === "string" ? literal(v, `${indent}  `) : undefined;
    if (lines !== undefined) {
      const [head, ...body] = lines;
      out.push(lead + head, ...body);
      continue;
    }
    const f = flow(v);
    const nested =
      !isScalar(v) && !(v instanceof Written) && (Array.isArray(v) ? v.length > 0 : Object.keys(v).length > 0);
    if (!nested || isTerm(v) || (lead.length + f.length <= 100 && !holdsLiteral(v))) out.push(lead + f);
    else {
      out.push(k === undefined ? `${indent}-` : `${indent}${scalar(k)}:`);
      block(v, `${indent}  `, out);
    }
  }
}

/**
 * Writes result data as a YAML document, in block style, with each collection that fits on its line in flow
 * style, and each expression's term and each value kept as written ({@link Written}) in flow style wherever it is
 * (spec/format.md, Writing an expression). Strings
 * that YAML would read as something else are quoted, and a number that is not an integer, or is beyond ±(2⁵³ − 1),
 * is a quoted number atom. A string over several lines, as a value in block style, is a literal block scalar where
 * that reads back as the same string, and is quoted elsewhere, its line feeds escaped.
 *
 * @example
 * ```ts
 * writeYaml({ outcome: "rejected", failures: [{ check: "membership", at: "x[1]", value: Rat.of(3n, 2n) }] });
 * // "outcome: rejected\nfailures: [{check: membership, at: \"x[1]\", value: \"3/2\"}]\n"
 * ```
 */
export function writeYaml(d: ResultMap): string {
  if (Object.keys(d).length === 0) return "{}\n";
  const out: string[] = [];
  block(d, "", out);
  return `${out.join("\n")}\n`;
}
