/**
 * The system file (spec/format.md, Stage files: The system): resolve's output, written with every node named by
 * its name or its written path, never by an implementation's own `$n` numbering, and loaded back as a system that
 * determine and the later stages run on.
 *
 * {@link systemData} writes a {@link ResolvedCase} in the file's form, keys and orders: the parameters, variables,
 * accepted shapes and syms; each compound term by its path, with its binding time, and, for a term of an opened
 * division, the quotient or remainder it takes (spec/levels.md, L3); the yields; the equations; the opened
 * divisions; the checks that are not requirements; the requirements resolve doesn't decide, each guard a relation
 * over operands; and the given values, an instance with problems of its own as the list of its problems in place of
 * its values.
 *
 * {@link loadSystem} takes a file as written (spec/format.md, Running a case by stages): it builds the system from
 * the file's own nodes, guards included, and never reads or resolves text again. The file's form holds more than
 * this implementation's {@link System} keeps (binding times, divisions, the variables' and the dims' checks), so a
 * loaded system is printed again, and a file that doesn't print back the same is one this implementation can't
 * load, and is reported so, rather than run on a system that differs from it.
 *
 * @module
 */
import { compareStageData, yamlToData } from "./compare.js";
import { openDivisions, systemTerms } from "./divisions.js";
import { BindingTimes } from "./evaluate.js";
import { Excluded, Membership } from "./membership.js";
import { acceptPath, CASE, compareText, keyPath, type Path, termPath } from "./path.js";
import type { StageProblem } from "./problems.js";
import { Rat } from "./rational.js";
import type { At } from "./read.js";
import type { InstanceGiven, InvocationGiven, NameKind, ResolvedCase, ResolveOutcome } from "./resolve.js";
import type { ResultData, ResultMap } from "./result.js";
import { arityOk, isOperator, isRelation, type Relation, VALUE_OPERATORS, type ValueOperator } from "./syntax.js";
import {
  isWitnessState,
  type ParamDecl,
  type Rel,
  type Requirement,
  type RequiresDecl,
  type RuleDecl,
  type ShapeDecl,
  type SymDecl,
  type System,
  type Term,
  type VarDecl,
} from "./system.js";
import { problemsData } from "./tree.js";
import type { YEntry, YNode } from "./yaml.js";

// ---------------------------------------------------------------------------------------------------------------
// Printing.

function membershipData(m: Membership): ResultMap {
  return { ...m.data() };
}

/** An operand (spec/format.md, The system): a number, a name, or `{term: P}` for a compound term. */
function operand(t: Term): ResultData {
  switch (t.kind) {
    case "const":
      return t.value;
    case "param":
    case "var":
    case "sym":
      return t.name;
    case "op":
    case "if":
      return { term: t.at };
    case "part":
      // Resolve gives no part; an opened system's part written nowhere is its quotient or remainder.
      return t.written === undefined ? { [t.part]: t.division } : { term: t.at };
  }
}

function relationData(r: Rel): ResultData {
  return [r.rel, operand(r.lhs), operand(r.rhs)];
}

/** A requirement's or a declared requirement's guards, each a relation, under `when`: none when it has no guards. */
function whenData(rels: readonly Rel[]): Record<string, ResultData> {
  return rels.length > 0 ? { when: rels.map(relationData) } : {};
}

/**
 * The system of a resolved case as data, in the system file's form (spec/format.md, The system).
 *
 * @example
 * ```ts
 * const r = resolveCase(tree); // contract: {for_some: {h: {domain: int}}, accepts: {x: [[$add, h, 2]]}}
 * if (r.ok) systemData(r.resolved).equations;
 * // [{ at: "accepts.x[0]", left: { given: "$accept.x[0]" }, right: { term: "accepts.x[0]" } }]
 * ```
 */
export function systemData(resolved: ResolvedCase): ResultMap {
  const s = resolved.system;
  const times = new BindingTimes(s);
  const equalities = s.rules.filter((r) => r.rel.rel === "$eq");
  const comparisons = s.rules.filter((r) => r.rel.rel !== "$eq");
  // Each accepted dim, with the path of its given value.
  const dims = s.accepts.flatMap((a) => a.dims.map((d, i) => ({ d, given: acceptPath(a.name, i) })));

  const sorted = systemTerms(s);
  const { divisions, of } = openDivisions(s, sorted);

  const terms: Record<string, ResultData> = {};
  for (const [at, t] of sorted) {
    const time = times.term(t);
    if (t.kind === "if") {
      terms[at] = { apply: "$if", relation: relationData(t.cond), args: [operand(t.then), operand(t.else)], time };
    } else if (t.kind === "op") {
      const division = of.get(at);
      const value = division === undefined ? {} : { value: { [t.op === "$mod" ? "remainder" : "quotient"]: division } };
      terms[at] = { apply: t.op, args: t.args.map(operand), ...value, time };
    }
  }

  const byAt = (a: ResultMap, b: ResultMap) => compareText(a.at as string, b.at as string);
  const equations: ResultMap[] = [
    ...dims.map(({ d, given }) => ({ at: d.at, left: { given }, right: operand(d) })),
    ...equalities.map((r) => ({ at: r.at, left: operand(r.rel.lhs), right: operand(r.rel.rhs) })),
  ].sort(byAt);
  const checks: ResultMap[] = [
    ...dims.map(({ d, given }) => ({ at: d.at, of: { given }, membership: membershipData(Membership.INT_GE_1) })),
    ...s.variables.map((v) => ({ at: v.at, of: v.name, membership: membershipData(v.membership) })),
    ...comparisons.map((r) => ({ at: r.at, relation: relationData(r.rel) })),
    ...s.requires.map((q) => ({
      at: q.at,
      of: operand(q.term),
      membership: membershipData(q.membership),
      ...whenData(q.when),
    })),
  ].sort(byAt);
  const requirement = (time: "parameter" | "call") => (r: Requirement) => ({
    at: r.at,
    of: operand(r.operand),
    membership: membershipData(r.membership),
    ...whenData(r.guards),
    time,
  });
  const requirements = [...s.implied.map(requirement("parameter")), ...s.call.map(requirement("call"))].sort(byAt);

  const named = <T extends { name: string }>(xs: readonly T[], f: (x: T) => ResultData): ResultMap =>
    Object.fromEntries(xs.map((x) => [x.name, f(x)]));
  const system: Record<string, ResultData> = {
    params: named(s.params, (p) => membershipData(p.membership)),
    variables: named(s.variables, (v) => ({
      ...membershipData(v.membership),
      ...(v.witness === "internal" ? { witness: "internal" } : {}),
    })),
    accepts: named(s.accepts, (a) => Rat.of(BigInt(a.dims.length))),
    syms: s.syms.map((sym) => ({
      name: sym.name,
      be: operand(sym.def),
      ...(sym.membership === undefined ? {} : { membership: membershipData(sym.membership) }),
      time: times.term(sym.def),
    })),
    terms,
    yields: named(s.yields, (y) => y.dims.map(operand)),
    equations,
    divisions: divisions.map((d) => ({
      at: d.at,
      dividend: operand(d.dividend),
      divisor: d.divisor === undefined ? Rat.ONE : operand(d.divisor),
    })),
    checks,
    requirements,
  };
  if (resolved.instances !== undefined) {
    system.instances = named(resolved.instances, (i) =>
      i.kind === "invalid"
        ? i.problems.map((p) => ({ at: p.at, code: p.code }))
        : Object.fromEntries([...i.values].map(([k, v]) => [k, v.value])),
    );
  }
  if (resolved.invocations.length > 0) {
    system.invocations = named(resolved.invocations, (i) => ({
      ...(i.instance === undefined ? {} : { instance: i.instance }),
      shapes: Object.fromEntries([...i.shapes].map(([k, dims]) => [k, dims.map((d) => d.value)])),
    }));
  }
  return system;
}

/**
 * Resolve's stage file as data (spec/format.md, Stage files): `{outcome: valid, system}`, or
 * `{outcome: invalid, problems}`.
 */
export function resolveStageData(r: ResolveOutcome): ResultMap {
  return r.ok ? { outcome: "valid", system: systemData(r.resolved) } : problemsData(r.problems);
}

// ---------------------------------------------------------------------------------------------------------------
// Loading.

/** Every guarantee: a loaded system must print back exactly as the file holds it. */
const FULL = { diagnostics: true, pruning: true, stages: true } as const;

/** Why a system file can't be loaded: where in the file, and what is wrong there. */
export class LoadError extends Error {
  /** The path into the file, keys joined by `.`. */
  readonly at: string;

  constructor(at: string, message: string) {
    super(`${at}: ${message}`);
    this.at = at;
  }
}

function fail(at: string, message: string): never {
  throw new LoadError(at, message);
}

function mapEntries(n: YNode | undefined, at: string): readonly YEntry[] {
  if (n?.kind !== "map") fail(at, "a map is needed here");
  return n.entries;
}

function field(n: YNode | undefined, at: string, key: string): YNode | undefined {
  return mapEntries(n, at).find((e) => e.text === key)?.value;
}

function required(n: YNode | undefined, at: string, key: string): YNode {
  return field(n, at, key) ?? fail(`${at}.${key}`, "a required key is absent");
}

function onlyKeys(n: YNode | undefined, at: string, keys: readonly string[]): void {
  for (const e of mapEntries(n, at)) if (!keys.includes(e.text)) fail(`${at}.${e.text}`, "a key the file doesn't have");
}

function items(n: YNode | undefined, at: string): readonly YNode[] {
  if (n?.kind !== "seq") fail(at, "a list is needed here");
  return n.items;
}

function text(n: YNode | undefined, at: string): string {
  if (n?.kind !== "str") fail(at, "a string is needed here");
  return n.value;
}

function number(n: YNode | undefined, at: string): Rat {
  if (n?.kind === "int") return Rat.of(n.value);
  const v = n?.kind === "str" ? Rat.parse(n.value) : undefined;
  return v ?? fail(at, "a number is needed here");
}

const MEMBERSHIP_KEYS = ["domain", "ge", "gt", "le", "lt", "ne", "mod", "rem"] as const;

/** A membership's `ne`, as the system writes it: a number for one value, a list of two or more, increasing. */
function excluded(n: YNode, at: string): Excluded {
  if (n.kind !== "seq") return Excluded.make([number(n, at)]);
  if (n.items.length < 2) fail(at, "an ne list holds at least two numbers");
  try {
    return Excluded.make(n.items.map((x, i) => number(x, `${at}[${i}]`)));
  } catch (e) {
    return fail(at, e instanceof Error ? e.message : String(e));
  }
}

/** A membership, written expanded: `domain` is `int` or `rat`. */
function membership(n: YNode | undefined, at: string, extra: readonly string[] = []): Membership {
  onlyKeys(n, at, [...MEMBERSHIP_KEYS, ...extra]);
  const domain = text(required(n, at, "domain"), `${at}.domain`);
  if (domain !== "int" && domain !== "rat") fail(`${at}.domain`, "an expanded membership's domain is int or rat");
  const num = (k: string) => {
    const v = field(n, at, k);
    return v === undefined ? undefined : number(v, `${at}.${k}`);
  };
  const [ge, gt, le, lt, mod, rem] = ["ge", "gt", "le", "lt", "mod", "rem"].map(num);
  const neNode = field(n, at, "ne");
  const ne = neNode === undefined ? undefined : excluded(neNode, `${at}.ne`);
  if (ge !== undefined && gt !== undefined) fail(at, "ge with gt");
  if (le !== undefined && lt !== undefined) fail(at, "le with lt");
  const lower = ge ?? gt;
  const upper = le ?? lt;
  if (rem !== undefined && mod === undefined) fail(`${at}.rem`, "rem without mod");
  if ((mod !== undefined && !mod.isInteger()) || (rem !== undefined && !rem.isInteger())) {
    fail(at, "mod and rem are integers");
  }
  try {
    return Membership.make({
      domain,
      lower: lower === undefined ? undefined : { strict: gt !== undefined, value: lower },
      upper: upper === undefined ? undefined : { strict: lt !== undefined, value: upper },
      ne,
      residue: mod === undefined ? undefined : { mod: mod.num, rem: rem?.num ?? 0n },
    });
  } catch (e) {
    return fail(at, e instanceof Error ? e.message : String(e));
  }
}

/** The shape and index of an accepted dim's path. */
function acceptedDim(at: string): { shape: string; index: number } | undefined {
  const m = /^accepts\.([A-Za-z_][A-Za-z0-9_]*)\[(0|[1-9][0-9]*)\]$/.exec(at);
  return m === null ? undefined : { shape: m[1] as string, index: Number(m[2]) };
}

/** The name of an entry's path in the contract's `section`. */
function entryName(at: string, section: string): string | undefined {
  const m = new RegExp(`^${section}\\.([A-Za-z_][A-Za-z0-9_]*)$`).exec(at);
  return m?.[1];
}

/** Builds the system's nodes from the file's operands and its terms. */
class Loader {
  readonly names = new Map<string, NameKind>();
  private readonly built = new Map<Path, Term>();
  private readonly building = new Set<Path>();
  private readonly terms: ReadonlyMap<string, YNode>;

  constructor(terms: ReadonlyMap<string, YNode>) {
    this.terms = terms;
  }

  /** An operand, written at `where` in the file; a name or a number stands at the term path `at`. */
  operand(n: YNode | undefined, where: string, at: Path): Term {
    if (n?.kind === "int") return { kind: "const", value: Rat.of(n.value), at };
    if (n?.kind === "str") {
      const v = Rat.parse(n.value);
      if (v !== undefined) return { kind: "const", value: v, at };
      const kind = this.names.get(n.value) ?? fail(where, `'${n.value}' names no parameter, variable or sym`);
      return { kind, name: n.value, at };
    }
    onlyKeys(n, where, ["term"]);
    return this.term(text(required(n, where, "term"), `${where}.term`), `${where}.term`);
  }

  /** The compound term at path `p`, built once. */
  term(p: Path, where: string): Term {
    const known = this.built.get(p);
    if (known !== undefined) return known;
    const node = this.terms.get(p) ?? fail(where, `no term is at '${p}'`);
    if (this.building.has(p)) fail(`terms.${p}`, "the term contains itself");
    this.building.add(p);
    const at = `terms.${p}`;
    onlyKeys(node, at, ["apply", "relation", "args", "value", "time"]);
    const apply = text(required(node, at, "apply"), `${at}.apply`);
    if (!(VALUE_OPERATORS as readonly string[]).includes(apply)) fail(`${at}.apply`, `'${apply}' is no operator`);
    const op = apply as ValueOperator;
    const args = items(required(node, at, "args"), `${at}.args`);
    let t: Term;
    if (op === "$if") {
      if (args.length !== 2) fail(`${at}.args`, "an $if has its two branches written out");
      const r = items(required(node, at, "relation"), `${at}.relation`);
      const cond = this.relation(r, `${at}.relation`, termPath(p, "$if", 0));
      const then = this.operand(args[0], `${at}.args[0]`, termPath(p, "$if", 1));
      t = { kind: "if", cond, then, else: this.operand(args[1], `${at}.args[1]`, termPath(p, "$if", 2)), at: p };
    } else {
      if (field(node, at, "relation") !== undefined) fail(`${at}.relation`, "only an $if has a relation");
      if (!arityOk(op, args.length)) fail(`${at}.args`, `'${op}' doesn't take ${args.length} arguments`);
      t = { kind: "op", op, args: args.map((a, i) => this.operand(a, `${at}.args[${i}]`, termPath(p, op, i))), at: p };
    }
    this.building.delete(p);
    this.built.set(p, t);
    return t;
  }

  /** A relation, `[rel, a, b]`, at term path `at`. */
  relation(r: readonly YNode[], where: string, at: Path): Rel {
    const [rel, a, b] = r;
    const word = text(rel, `${where}[0]`);
    if (r.length !== 3 || !isOperator(word) || !isRelation(word)) fail(where, "a relation is [rel, a, b]");
    return {
      rel: word as Relation,
      lhs: this.operand(a, `${where}[1]`, termPath(at, word, 0)),
      rhs: this.operand(b, `${where}[2]`, termPath(at, word, 1)),
      at,
    };
  }

  /** A list of guards under `when`, each a relation, `[rel, a, b]`; the `i`th at the term path `at(i)`. */
  guards(n: YNode | undefined, where: string, at: (i: number) => Path): Rel[] {
    return (n === undefined ? [] : items(n, where)).map((g, i) =>
      this.relation(items(g, `${where}[${i}]`), `${where}[${i}]`, at(i)),
    );
  }
}

/** A list of problems, each `{at, code}`, at `where` in the file. */
function problemList(n: YNode, where: string): StageProblem[] {
  return items(n, where).map((p, i) => {
    const at = `${where}[${i}]`;
    onlyKeys(p, at, ["at", "code"]);
    return { at: text(required(p, at, "at"), `${at}.at`), code: text(required(p, at, "code"), `${at}.code`) };
  });
}

/** A loaded stage file: the resolved case it holds, or the problems of an invalid one. */
export type LoadedStage =
  | { readonly ok: true; readonly resolved: ResolvedCase }
  | { readonly ok: false; readonly problems: readonly StageProblem[] };

/**
 * Loads resolve's stage file, as read from YAML: the system it holds, taken as written, or the problems of an
 * invalid case. Throws a {@link LoadError} for a file this implementation can't load, among them one whose system
 * doesn't print back as the file holds it.
 *
 * @example
 * ```ts
 * const y = readYaml(text); // the text of levels/l0/rounds/resolved.yaml, with its tests' resolved put back
 * if (!isYamlFailure(y)) loadSystem(y); // { ok: true, resolved: { system: …, instances: undefined, invocations: […] } }
 * ```
 */
export function loadSystem(file: YNode): LoadedStage {
  const outcome = text(required(file, "(root)", "outcome"), "outcome");
  if (outcome === "invalid") {
    onlyKeys(file, "(root)", ["outcome", "problems"]);
    return { ok: false, problems: problemList(required(file, "(root)", "problems"), "problems") };
  }
  if (outcome !== "valid") fail("outcome", "an outcome is valid or invalid");
  onlyKeys(file, "(root)", ["outcome", "system"]);
  const s = required(file, "(root)", "system");
  const keys = [
    "params",
    "variables",
    "accepts",
    "syms",
    "terms",
    "yields",
    "equations",
    "divisions",
    "checks",
    "requirements",
  ];
  onlyKeys(s, "system", [...keys, "instances", "invocations"]);
  const get = (k: string) => required(s, "system", k);

  const termNodes = new Map(mapEntries(get("terms"), "system.terms").map((e) => [e.text, e.value]));
  const ld = new Loader(termNodes);

  const params: ParamDecl[] = mapEntries(get("params"), "system.params").map((e) => ({
    name: e.text,
    at: keyPath("params", e.text),
    membership: membership(e.value, `system.params.${e.text}`),
  }));
  const variables: VarDecl[] = mapEntries(get("variables"), "system.variables").map((e) => {
    const at = `system.variables.${e.text}`;
    const written = field(e.value, at, "witness");
    const witness = written === undefined ? "public" : text(written, `${at}.witness`);
    if (!isWitnessState(witness)) fail(`${at}.witness`, "witness is public or internal");
    return {
      name: e.text,
      at: keyPath("for_some", e.text),
      membership: membership(e.value, at, ["witness"]),
      witness,
    };
  });
  // Each accepted shape, in the order written, with its number of dims: its dims are filled from its equations.
  const acceptedDims = new Map<string, { count: number; dims: Map<number, Term> }>();
  for (const e of mapEntries(get("accepts"), "system.accepts")) {
    const where = `system.accepts.${e.text}`;
    const count = number(e.value, where);
    if (!count.isInteger() || count.num < 0n) fail(where, "an accepted shape's number of dims is an integer >= 0");
    acceptedDims.set(e.text, { count: Number(count.num), dims: new Map() });
  }
  const symNodes = items(get("syms"), "system.syms");
  const symNames = symNodes.map((n, i) => text(required(n, `system.syms[${i}]`, "name"), `system.syms[${i}].name`));
  for (const [name, kind] of [
    ...params.map((p) => [p.name, "param"] as const),
    ...variables.map((v) => [v.name, "var"] as const),
    ...symNames.map((n) => [n, "sym"] as const),
  ]) {
    if (ld.names.has(name)) fail("system", `'${name}' is named twice`);
    ld.names.set(name, kind);
  }

  const syms: SymDecl[] = [];
  symNodes.forEach((n, i) => {
    const where = `system.syms[${i}]`;
    onlyKeys(n, where, ["name", "be", "membership", "time"]);
    const name = symNames[i] as string;
    const m = field(n, where, "membership");
    const entry = keyPath("let", name);
    const def = ld.operand(required(n, where, "be"), `${where}.be`, m === undefined ? entry : `${entry}.be`);
    // A sym reads only parameters, variables and the syms before it, so that evaluating one always ends.
    const later = new Set(symNames.slice(i));
    const reads = (t: Term): boolean =>
      t.kind === "sym"
        ? later.has(t.name)
        : t.kind === "op"
          ? t.args.some(reads)
          : t.kind === "if" && [t.cond.lhs, t.cond.rhs, t.then, t.else].some(reads);
    if (reads(def)) fail(`${where}.be`, "a sym reads itself or a later sym");
    syms.push({ name, at: entry, def, membership: m === undefined ? undefined : membership(m, `${where}.membership`) });
  });

  const rules: RuleDecl[] = [];
  items(get("equations"), "system.equations").forEach((n, i) => {
    const where = `system.equations[${i}]`;
    onlyKeys(n, where, ["at", "left", "right"]);
    const at = text(required(n, where, "at"), `${where}.at`);
    const dim = acceptedDim(at);
    if (dim !== undefined) {
      const left = required(n, where, "left");
      onlyKeys(left, `${where}.left`, ["given"]);
      if (text(required(left, `${where}.left`, "given"), `${where}.left.given`) !== acceptPath(dim.shape, dim.index)) {
        fail(`${where}.left`, "an accepted dim's equation has its given value on the left");
      }
      const shape = acceptedDims.get(dim.shape) ?? fail(`${where}.at`, `'${dim.shape}' is no accepted shape`);
      if (dim.index >= shape.count) fail(`${where}.at`, `'${dim.shape}' has ${shape.count} dims`);
      if (shape.dims.has(dim.index)) fail(`${where}.at`, "an accepted dim has one equation");
      shape.dims.set(dim.index, ld.operand(required(n, where, "right"), `${where}.right`, at));
      return;
    }
    const name = entryName(at, "rules") ?? fail(`${where}.at`, "an equation is an accepted dim or an equality rule");
    const lhs = ld.operand(required(n, where, "left"), `${where}.left`, termPath(at, "$eq", 0));
    const rhs = ld.operand(required(n, where, "right"), `${where}.right`, termPath(at, "$eq", 1));
    rules.push({ name, at, rel: { rel: "$eq", lhs, rhs, at } });
  });

  const requires: RequiresDecl[] = [];
  items(get("checks"), "system.checks").forEach((n, i) => {
    const where = `system.checks[${i}]`;
    const at = text(required(n, where, "at"), `${where}.at`);
    const rule = entryName(at, "rules");
    const declared = entryName(at, "requires");
    if (rule !== undefined) {
      onlyKeys(n, where, ["at", "relation"]);
      rules.push({
        name: rule,
        at,
        rel: ld.relation(items(required(n, where, "relation"), `${where}.relation`), `${where}.relation`, at),
      });
    } else if (declared !== undefined) {
      onlyKeys(n, where, ["at", "of", "membership", "when"]);
      requires.push({
        name: declared,
        at,
        term: ld.operand(required(n, where, "of"), `${where}.of`, `${at}.term`),
        when: ld.guards(field(n, where, "when"), `${where}.when`, (j) => `${at}.when[${j}]`),
        membership: membership(required(n, where, "membership"), `${where}.membership`),
      });
    } else {
      // A variable's membership and an accepted dim's: the variables and the equations hold them already, and the
      // printed system is checked against the file below.
      onlyKeys(n, where, ["at", "of", "membership"]);
    }
  });

  const implied: Requirement[] = [];
  const call: Requirement[] = [];
  items(get("requirements"), "system.requirements").forEach((n, i) => {
    const where = `system.requirements[${i}]`;
    onlyKeys(n, where, ["at", "of", "membership", "when", "time"]);
    const at = text(required(n, where, "at"), `${where}.at`);
    const r: Requirement = {
      at,
      operand: ld.operand(required(n, where, "of"), `${where}.of`, at),
      membership: membership(required(n, where, "membership"), `${where}.membership`),
      guards: ld.guards(field(n, where, "when"), `${where}.when`, () => at),
    };
    const time = text(required(n, where, "time"), `${where}.time`);
    if (time === "parameter") implied.push(r);
    else if (time === "call") call.push(r);
    else fail(`${where}.time`, "a requirement's time is parameter or call");
  });

  const yields: ShapeDecl[] = mapEntries(get("yields"), "system.yields").map((e) => {
    const at = keyPath("yields", e.text);
    if (acceptedDims.has(e.text)) fail(`system.yields.${e.text}`, "a shape is accepted or yielded, not both");
    const dims = items(e.value, `system.yields.${e.text}`).map((d, i) =>
      ld.operand(d, `system.yields.${e.text}[${i}]`, `${at}[${i}]`),
    );
    return { name: e.text, at, dims };
  });

  const instancesNode = field(s, "system", "instances");
  const instances: InstanceGiven[] | undefined =
    instancesNode === undefined
      ? undefined
      : mapEntries(instancesNode, "system.instances").map((e): InstanceGiven => {
          const key = `instances.${e.text}`;
          const at = keyPath(CASE, key);
          // An instance with problems of its own holds the list of its problems in place of its values.
          if (e.value.kind === "seq")
            return { kind: "invalid", name: e.text, at, problems: problemList(e.value, `system.${key}`) };
          const values = new Map<string, At<Rat>>();
          for (const v of mapEntries(e.value, `system.${key}`)) {
            values.set(v.text, { value: number(v.value, `system.${key}.${v.text}`), at: `${at}.${v.text}` });
          }
          return { kind: "values", name: e.text, at, values };
        });
  const invocationsNode = field(s, "system", "invocations");
  const invocations: InvocationGiven[] = (
    invocationsNode === undefined ? [] : mapEntries(invocationsNode, "system.invocations")
  ).map((e) => {
    const key = `invocations.${e.text}`;
    const at = keyPath(CASE, key);
    onlyKeys(e.value, `system.${key}`, ["instance", "shapes"]);
    const inst = field(e.value, `system.${key}`, "instance");
    const shapes = new Map<string, readonly At<Rat>[]>();
    for (const sh of mapEntries(required(e.value, `system.${key}`, "shapes"), `system.${key}.shapes`)) {
      const p = `${key}.shapes.${sh.text}`;
      shapes.set(
        sh.text,
        items(sh.value, `system.${p}`).map((v, i) => ({
          value: number(v, `system.${p}[${i}]`),
          at: `${keyPath(CASE, p)}[${i}]`,
        })),
      );
    }
    return {
      name: e.text,
      at,
      instance: inst === undefined ? undefined : text(inst, `system.${key}.instance`),
      shapes,
    };
  });

  const accepts: ShapeDecl[] = [...acceptedDims].map(([name, shape]) => {
    const dims = Array.from(
      { length: shape.count },
      (_, i) => shape.dims.get(i) ?? fail("system.equations", `'${name}' has no equation for dim ${i}`),
    );
    return { name, at: keyPath("accepts", name), dims };
  });
  // Invoke reads each accepted shape's given dims: an invocation gives exactly the accepted shapes, each whole.
  for (const i of invocations) {
    const where = `system.invocations.${i.name}.shapes`;
    for (const name of i.shapes.keys()) if (!acceptedDims.has(name)) fail(`${where}.${name}`, "no such accepted shape");
    for (const a of accepts) {
      const given = i.shapes.get(a.name) ?? fail(where, `'${a.name}' is not given`);
      if (given.length !== a.dims.length) fail(`${where}.${a.name}`, `'${a.name}' has ${a.dims.length} dims`);
    }
  }

  const byAt = (a: { at: Path }, b: { at: Path }) => compareText(a.at, b.at);
  const system: System = {
    params,
    variables,
    syms,
    rules: rules.sort(byAt),
    requires: requires.sort(byAt),
    accepts,
    yields,
    implied: implied.sort(byAt),
    call: call.sort(byAt),
  };
  const resolved: ResolvedCase = { system, instances, invocations };

  const differences = compareStageData(yamlToData(file), resolveStageData({ ok: true, resolved }), FULL);
  const first = differences[0];
  if (first !== undefined) {
    fail(first.at, `the loaded system prints ${first.actual} where the file holds ${first.expected}`);
  }
  return { ok: true, resolved };
}
