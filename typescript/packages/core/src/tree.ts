/**
 * The tree file (spec/format.md, Stage files: The tree): read's output, written as its case in normal form.
 *
 * {@link treeData} writes a {@link CaseTree} as the case document that reading gives it back from: keys in the
 * format's order, a contract's `name`, `label` and `description` first, each as read; named maps' entries in the
 * order written, each term a flow list, numbers reduced, memberships as written (a named class stays named, a
 * written `rem: 0` stays), `$if`'s short forms kept. A section with no entries is left out, apart from `params` and
 * `instances`, which are written whenever the case writes them, and `for_some`, which is required. An instance with
 * problems of its own is written as its YAML value, as written ({@link Written}), so that reading the tree finds the
 * same problems: a quoted number stays quoted. A description over several lines is written as a literal block
 * scalar where it reads back the same (result.ts, `writeYaml`).
 * {@link readStageData} is the whole file's data: the tree, or read's problems.
 *
 * @module
 */

import { type Expr, exprData } from "./expr.js";
import type { Problem } from "./problems.js";
import type { Rat } from "./rational.js";
import type {
  CaseTree,
  Entry,
  InstanceTree,
  InvocationTree,
  LetTree,
  MembershipTree,
  ReadOutcome,
  RequiresTree,
} from "./read.js";
import { type ResultData, type ResultMap, Written } from "./result.js";

/** A membership's keys, as written, in the format's order. */
function membershipKeys(m: MembershipTree): Record<string, ResultData> {
  const out: Record<string, ResultData> = { domain: m.domain.value };
  for (const k of ["ge", "gt", "le", "lt", "ne", "mod", "rem"] as const) {
    const v = m[k];
    if (v !== undefined) out[k] = v.value;
  }
  if (m.witness !== undefined) out.witness = m.witness.value;
  return out;
}

function named<T>(entries: readonly Entry<T>[], f: (v: T) => ResultData): ResultMap {
  const out: Record<string, ResultData> = {};
  for (const e of entries) out[e.name] = f(e.value);
  return out;
}

function letData(l: LetTree): ResultData {
  return l.membership === undefined ? exprData(l.be) : { be: exprData(l.be), ...membershipKeys(l.membership) };
}

function requiresData(q: RequiresTree): ResultData {
  return {
    term: exprData(q.term),
    ...membershipKeys(q.membership),
    ...(q.when.length > 0 ? { when: q.when.map(exprData) } : {}),
  };
}

function instanceData(i: InstanceTree): ResultData {
  return i.ok ? named(i.values, (v): Rat => v.value) : new Written(i.written);
}

function invocationData(i: InvocationTree): ResultData {
  const out: Record<string, ResultData> = {};
  if (i.instance !== undefined) out.instance = i.instance.value;
  if (i.shapes.length > 0) out.shapes = named(i.shapes, (dims) => dims.map((d) => d.value));
  return out;
}

/**
 * A tree as data, in normal form (spec/format.md, The tree). Reading {@link writeYaml}'s text of it gives back the
 * same tree.
 *
 * @example
 * ```ts
 * const r = readCase("contract: {for_some: {h: {domain: int_ge_1}}, let: {}, accepts: {a: [[$if, [$lt, h, 4], h]]}}");
 * if (r.ok) treeData(r.tree);
 * // { contract: { for_some: { h: { domain: "int_ge_1" } }, accepts: { a: [["$if", ["$lt", "h", 4], "h"]] } } }
 * ```
 */
export function treeData(t: CaseTree): ResultMap {
  const c = t.contract;
  const contract: Record<string, ResultData> = {};
  if (c.name !== undefined) contract.name = c.name.value;
  if (c.label !== undefined) contract.label = c.label.value.text;
  if (c.description !== undefined) contract.description = c.description.value.text;
  if (c.params !== undefined) contract.params = named(c.params, membershipKeys);
  contract.for_some = named(c.forSome, membershipKeys);
  if (c.let.length > 0) contract.let = named(c.let, letData);
  if (c.rules.length > 0) contract.rules = named(c.rules, exprData);
  if (c.requires.length > 0) contract.requires = named(c.requires, requiresData);
  const dims = (ds: readonly Expr[]) => ds.map(exprData);
  if (c.accepts.length > 0) contract.accepts = named(c.accepts, dims);
  if (c.yields.length > 0) contract.yields = named(c.yields, dims);
  const out: Record<string, ResultData> = { contract };
  if (t.instances !== undefined) {
    out.instances = named(t.instances, instanceData);
  }
  if (t.invocations.length > 0) out.invocations = named(t.invocations, invocationData);
  return out;
}

/** An invalid stage's output: `{outcome: invalid, problems}`, each problem as `{at, code}`. */
export function problemsData(problems: readonly Problem[]): ResultMap {
  return { outcome: "invalid", problems: problems.map((p) => ({ at: p.at, code: p.code })) };
}

/**
 * Read's stage file as data (spec/format.md, Stage files): the tree, or `{outcome: invalid, problems}`.
 *
 * @example
 * ```ts
 * readStageData(readCase("a: 1\na: 2")); // { outcome: "invalid", problems: [{ at: "$case", code: "yaml" }] }
 * ```
 */
export function readStageData(r: ReadOutcome): ResultMap {
  return r.ok ? treeData(r.tree) : problemsData(r.problems);
}
