/**
 * Stage 2, resolve (spec/stages.md): the tree of the document to the purified {@link System}, and the case's given
 * values checked against it, or resolve's problems.
 *
 * Resolve names every term (spec/format.md, Resolving a case), expands named classes and `$if`'s short forms, checks the
 * memberships' forms and the given values, finds each operator's requirements with their guards, decides the guards and
 * requirements over constants alone (`operand_domain`), and sorts the rest into implied rules and call requirements by
 * their binding times. A requirement whose operand is a constant in its membership is none of these. A constant node
 * whose value is past the bound, where its guards hold, is `bound`. The written rules and the declared requirements
 * over constants alone are checked here too (`never_holds`), and are not kept in the system, so no later stage checks
 * them again. Each variable is public or internal: as its `witness` says, or by default public when a dim of `accepts`
 * or `yields` names it as an atom, and internal otherwise. It is the same at every level: it resolves every operator
 * and relation, whatever the profile (spec/levels.md, What a level cuts).
 *
 * An instance's problems, a missing or unknown parameter, or read's inside its values, are its own, not the case's
 * (spec/format.md, `instances`): the instance is kept as an invalid {@link InstanceGiven}, and the case stays valid.
 *
 * @module
 */
import { boundChecks, boundTime } from "./bound.js";
import { BindingTimes, CONSTANTS_ONLY, Evaluator, OPERAND_REQUIREMENTS } from "./evaluate.js";
import type { Expr } from "./expr.js";
import { Excluded, Membership } from "./membership.js";
import { CASE, compareText, keyPath, type Path, termPath } from "./path.js";
import { type Problem, type StageProblem, sortProblems } from "./problems.js";
import { Rat } from "./rational.js";
import type { At, CaseTree, Entry, MembershipTree } from "./read.js";
import { isRelation, negateRelation } from "./syntax.js";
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

/**
 * An instance's given parameter values, or, when they have problems of their own, read's or resolve's, those
 * problems, ordered by path then code: such an instance is `invalid`, and the case stays valid.
 */
export type InstanceGiven =
  | {
      readonly kind: "values";
      /** The instance's name. */
      readonly name: string;
      /** Its entry's path. */
      readonly at: Path;
      /** Each parameter's value, with its path. */
      readonly values: ReadonlyMap<string, At<Rat>>;
    }
  | {
      readonly kind: "invalid";
      /** The instance's name. */
      readonly name: string;
      /** Its entry's path. */
      readonly at: Path;
      /** Its problems, at paths inside its entry. */
      readonly problems: readonly StageProblem[];
    };

/** An invocation's given values. */
export interface InvocationGiven {
  /** The invocation's id. */
  readonly name: string;
  /** Its entry's path. */
  readonly at: Path;
  /** The instance it runs under; `undefined` for a contract with no parameters. */
  readonly instance: string | undefined;
  /** Each accepted shape's given dims, with their paths. */
  readonly shapes: ReadonlyMap<string, readonly At<Rat>[]>;
}

/** A valid case, resolved. */
export interface ResolvedCase {
  /** The contract's purified system. */
  readonly system: System;
  /** The instances, or `undefined` when the case has none. */
  readonly instances: readonly InstanceGiven[] | undefined;
  /** The invocations. */
  readonly invocations: readonly InvocationGiven[];
}

/** What resolve gives: the resolved case, or the problems of an invalid one, in the result's order. */
export type ResolveOutcome =
  | { readonly ok: true; readonly resolved: ResolvedCase }
  | { readonly ok: false; readonly problems: Problem[] };

/** What a name in an expression refers to: a parameter, a variable or a sym. */
export type NameKind = "param" | "var" | "sym";

type NameRef = { readonly kind: NameKind; readonly index: number };

/** A requirement as found, before its constant guards are decided. */
interface Found {
  readonly at: Path;
  readonly operand: Term;
  readonly membership: Membership;
  readonly guards: readonly Rel[];
}

const ZERO: Term = { kind: "const", value: Rat.ZERO, at: "" };

class Resolver {
  readonly problems: Problem[] = [];
  readonly names = new Map<string, NameRef>();

  problem(at: Path, code: Problem["code"], message: string): void {
    this.problems.push({ at, code, message });
  }

  /** Defines the names of one namespace in order, reporting each name already defined. */
  define(entries: readonly Entry<unknown>[], kind: NameRef["kind"]): void {
    entries.forEach((e, index) => {
      if (this.names.has(e.name)) this.problem(e.at, "duplicate_name", `'${e.name}' is already defined`);
      else this.names.set(e.name, { kind, index });
    });
  }

  /** Resolves an expression in a value's position. `letIndex` is the index of the `let` entry it defines, if any. */
  value(e: Expr, letIndex?: number): Term | undefined {
    switch (e.kind) {
      case "number":
        return { kind: "const", value: e.value, at: e.at };
      case "name": {
        const ref = this.names.get(e.name);
        if (ref === undefined) {
          this.problem(e.at, "unknown_name", `'${e.name}' is not defined`);
          return undefined;
        }
        if (ref.kind === "sym" && letIndex !== undefined && ref.index >= letIndex) {
          this.problem(e.at, "let_order", `'${e.name}' is this sym or a later one`);
          return undefined;
        }
        return { kind: ref.kind, name: e.name, at: e.at };
      }
      case "list": {
        if (isRelation(e.op)) {
          for (const a of e.args) this.value(a, letIndex);
          this.problem(e.at, "relation_position", "a relation stands where a value is needed");
          return undefined;
        }
        if (e.op === "$if") {
          const [c, t, f] = e.args as [Expr, Expr | undefined, Expr | undefined];
          const cond = this.rel(c, letIndex);
          const then: Term | undefined =
            t === undefined ? { kind: "const", value: Rat.ONE, at: termPath(e.at, "$if", 1) } : this.value(t, letIndex);
          const els: Term | undefined =
            f === undefined
              ? { kind: "const", value: Rat.ZERO, at: termPath(e.at, "$if", 2) }
              : this.value(f, letIndex);
          if (cond === undefined || then === undefined || els === undefined) return undefined;
          return { kind: "if", cond, then, else: els, at: e.at };
        }
        const args = e.args.map((a) => this.value(a, letIndex));
        if (args.some((a) => a === undefined)) return undefined;
        return { kind: "op", op: e.op, args: args as Term[], at: e.at };
      }
    }
  }

  /** Resolves an expression in a relation's position. */
  rel(e: Expr, letIndex?: number): Rel | undefined {
    if (e.kind !== "list" || !isRelation(e.op)) {
      this.value(e, letIndex);
      this.problem(e.at, "relation_position", "a value stands where a relation is needed");
      return undefined;
    }
    const [l, r] = e.args as [Expr, Expr];
    const lhs = this.value(l, letIndex);
    const rhs = this.value(r, letIndex);
    return lhs === undefined || rhs === undefined ? undefined : { rel: e.op, lhs, rhs, at: e.at };
  }

  /**
   * Checks a membership's form, and makes it. `witness` is allowed only in `for_some`, and only as `public` or
   * `internal`.
   */
  membership(m: MembershipTree, inForSome: boolean): Membership | undefined {
    const before = this.problems.length;
    const named = Membership.NAMED.get(m.domain.value);
    const known = named !== undefined || m.domain.value === "int" || m.domain.value === "rat";
    if (!known) this.problem(m.domain.at, "membership_form", `'${m.domain.value}' is not a domain`);
    const base = named?.data();
    const pairs: Record<string, string> = { ge: "gt", gt: "ge", le: "lt", lt: "le" };
    for (const k of ["ge", "gt", "le", "lt", "ne"] as const) {
      const written = m[k];
      if (written === undefined || base === undefined) continue;
      const pair = pairs[k];
      if (base[k] !== undefined || (pair !== undefined && base[pair as "ge"] !== undefined)) {
        this.problem(written.at, "membership_form", `the class '${m.domain.value}' already sets '${k}'`);
      }
    }
    if (m.gt !== undefined && m.ge !== undefined) this.problem(m.gt.at, "membership_form", "gt with ge");
    if (m.lt !== undefined && m.le !== undefined) this.problem(m.lt.at, "membership_form", "lt with le");
    const domain = base?.domain ?? (m.domain.value === "rat" ? "rat" : "int");
    if (known) {
      if (domain === "rat") {
        if (m.mod !== undefined) this.problem(m.mod.at, "membership_form", "mod needs domain int");
        if (m.rem !== undefined) this.problem(m.rem.at, "membership_form", "rem needs domain int");
      } else {
        const mod = m.mod?.value;
        const modOk = isModulus(mod);
        if (m.mod !== undefined && !modOk) this.problem(m.mod.at, "membership_form", "mod is an integer >= 1");
        if (m.rem !== undefined) {
          const rem = m.rem.value;
          // Against a `mod` that is itself wrong, `rem` is checked only to be an integer.
          if (m.mod === undefined) this.problem(m.rem.at, "membership_form", "rem needs mod");
          else if (!rem.isInteger()) this.problem(m.rem.at, "membership_form", "rem is an integer");
          else if (modOk && (rem.num < 0n || rem.num >= mod.num)) {
            this.problem(m.rem.at, "membership_form", "rem is an integer in [0, mod)");
          }
        }
      }
    }
    const ne = m.ne?.value;
    if (m.ne !== undefined && Array.isArray(ne)) {
      if (ne.length < 2) this.problem(m.ne.at, "membership_form", "an ne list holds at least two numbers");
      else if (ne.some((v, i) => i > 0 && (ne[i - 1] as Rat).compare(v) >= 0)) {
        this.problem(m.ne.at, "membership_form", "an ne list is in increasing order");
      }
    }
    if (m.witness !== undefined && !inForSome) {
      this.problem(m.witness.at, "membership_form", "witness is for for_some");
    } else if (m.witness !== undefined && !isWitnessState(m.witness.value)) {
      this.problem(m.witness.at, "membership_form", `'${m.witness.value}' is not public or internal`);
    }
    if (this.problems.length > before) return undefined;
    const lowerKey = m.ge ?? m.gt;
    const upperKey = m.le ?? m.lt;
    return Membership.make({
      domain,
      lower: lowerKey === undefined ? named?.lower : { strict: m.gt !== undefined, value: lowerKey.value },
      upper: upperKey === undefined ? named?.upper : { strict: m.lt !== undefined, value: upperKey.value },
      ne: ne === undefined ? named?.ne : Excluded.make(ne instanceof Rat ? [ne] : ne),
      residue: m.mod === undefined ? undefined : { mod: m.mod.value.num, rem: m.rem?.value.num ?? 0n },
    });
  }
}

/** Finds the operators' requirements under `t`, each with the guards under which forward evaluation reaches it. */
function findRequirements(t: Term, guards: readonly Rel[], out: Found[]): void {
  if (t.kind === "op") {
    for (const a of t.args) findRequirements(a, guards, out);
    for (const r of OPERAND_REQUIREMENTS[t.op]) {
      const operand = t.args[r.index] as Term;
      const exponent = t.args[1] as Term;
      const extra: Rel[] = r.whenExponentNegative ? [{ rel: "$lt", lhs: exponent, rhs: ZERO, at: exponent.at }] : [];
      out.push({ at: operand.at, operand, membership: r.membership, guards: [...guards, ...extra] });
    }
  } else if (t.kind === "if") {
    findRequirements(t.cond.lhs, guards, out);
    findRequirements(t.cond.rhs, guards, out);
    findRequirements(t.then, [...guards, t.cond], out);
    findRequirements(t.else, [...guards, { ...t.cond, rel: negateRelation(t.cond.rel) }], out);
  }
}

/** Adds each name that `e` reads as an atom, anywhere in it, to `out`. A sym's definition is not followed. */
function namesIn(e: Expr, out: Set<string>): void {
  if (e.kind === "name") out.add(e.name);
  else if (e.kind === "list") for (const a of e.args) namesIn(a, out);
}

/** Whether a value is a valid `mod`: an integer >= 1. */
function isModulus(v: Rat | undefined): v is Rat {
  return v?.isInteger() === true && v.num >= 1n;
}

function byAt(a: { at: Path }, b: { at: Path }): number {
  return compareText(a.at, b.at);
}

/**
 * Resolves a case's tree: the resolved case, or resolve's problems, ordered by path then code.
 *
 * @example
 * ```ts
 * const read = readCase("contract: {for_some: {h: {domain: rat}}, accepts: {a: [[$ratio, h, [$sub, 2, 2]]]}}");
 * if (read.ok) resolveCase(read.tree);
 * // { ok: false, problems: [{ at: "accepts.a[0].$ratio[1]", code: "operand_domain", … }] }
 * ```
 */
export function resolveCase(tree: CaseTree): ResolveOutcome {
  const r = new Resolver();
  const c = tree.contract;
  const params = c.params ?? [];

  // Namespaces: expressions' (params, for_some, let), then shapes' (accepts, yields).
  r.define(params, "param");
  r.define(c.forSome, "var");
  r.define(c.let, "sym");
  const shapeNames = new Set<string>();
  for (const s of [...c.accepts, ...c.yields]) {
    if (shapeNames.has(s.name)) r.problem(s.at, "duplicate_name", `the shape '${s.name}' is already defined`);
    shapeNames.add(s.name);
  }

  const paramDecls: ParamDecl[] = [];
  for (const p of params) {
    const m = r.membership(p.value, false);
    if (m !== undefined) paramDecls.push({ name: p.name, at: p.at, membership: m });
  }
  // A variable named in a dim of `accepts` or `yields` is public by default; any other is internal.
  const inDims = new Set<string>();
  for (const s of [...c.accepts, ...c.yields]) for (const d of s.value) namesIn(d, inDims);
  const varDecls: VarDecl[] = [];
  for (const v of c.forSome) {
    const m = r.membership(v.value, true);
    if (m === undefined) continue;
    const written = v.value.witness?.value;
    const byDefault = inDims.has(v.name) ? "public" : "internal";
    const witness = written !== undefined && isWitnessState(written) ? written : byDefault;
    varDecls.push({ name: v.name, at: v.at, membership: m, witness });
  }
  const symDecls: SymDecl[] = [];
  c.let.forEach((s, i) => {
    const def = r.value(s.value.be, i);
    const m = s.value.membership === undefined ? undefined : r.membership(s.value.membership, false);
    if (def !== undefined && (s.value.membership === undefined || m !== undefined)) {
      symDecls.push({ name: s.name, at: s.at, def, membership: m });
    }
  });
  const ruleDecls: RuleDecl[] = [];
  for (const rule of c.rules) {
    const rel = r.rel(rule.value);
    if (rel !== undefined) ruleDecls.push({ name: rule.name, at: rule.at, rel });
  }
  const requiresDecls: RequiresDecl[] = [];
  for (const q of c.requires) {
    const when = q.value.when.map((w) => r.rel(w));
    const term = r.value(q.value.term);
    const m = r.membership(q.value.membership, false);
    if (term !== undefined && m !== undefined && when.every((w) => w !== undefined)) {
      requiresDecls.push({ name: q.name, at: q.at, term, when: when as Rel[], membership: m });
    }
  }
  const shapes = (entries: readonly Entry<readonly Expr[]>[]): ShapeDecl[] =>
    entries.map((s) => ({
      name: s.name,
      at: s.at,
      dims: s.value.map((d) => r.value(d)).filter((d): d is Term => d !== undefined),
    }));
  const accepts = shapes(c.accepts);
  const yields = shapes(c.yields);

  const givens = resolveGivens(tree, r);

  // Requirements: the operators', the syms' declared memberships, and the yielded dims'.
  const found: Found[] = [];
  for (const s of symDecls) {
    findRequirements(s.def, [], found);
    if (s.membership !== undefined) {
      found.push({ at: s.at, operand: { kind: "sym", name: s.name, at: s.at }, membership: s.membership, guards: [] });
    }
  }
  for (const rule of ruleDecls) {
    findRequirements(rule.rel.lhs, [], found);
    findRequirements(rule.rel.rhs, [], found);
  }
  for (const q of requiresDecls) {
    q.when.forEach((w, i) => {
      findRequirements(w.lhs, q.when.slice(0, i), found);
      findRequirements(w.rhs, q.when.slice(0, i), found);
    });
    findRequirements(q.term, q.when, found);
  }
  for (const s of [...accepts, ...yields]) for (const d of s.dims) findRequirements(d, [], found);
  for (const s of yields) {
    for (const d of s.dims) found.push({ at: d.at, operand: d, membership: Membership.INT_GE_1, guards: [] });
  }

  const partial = { syms: symDecls };
  const constants = new Evaluator(partial, CONSTANTS_ONLY);
  const times = new BindingTimes(partial);
  const implied: Requirement[] = [];
  const call: Requirement[] = [];
  for (const f of found) {
    const guards: Rel[] = [];
    let applies = true;
    for (const g of f.guards) {
      const decided = times.rel(g) === "constant" ? constants.rel(g) : undefined;
      if (decided === false) applies = false;
      if (decided === undefined) guards.push(g);
    }
    if (!applies) continue;
    const req: Requirement = { at: f.at, operand: f.operand, membership: f.membership, guards };
    const operandTime = times.term(f.operand);
    const guardTimes = guards.map((g) => times.rel(g));
    const constant = operandTime === "constant" ? constants.term(f.operand) : undefined;
    // A constant operand in its membership holds whatever any value is: it is no requirement at any binding time.
    if (constant !== undefined && f.membership.contains(constant)) continue;
    if (operandTime === "constant" && guardTimes.every((t) => t === "constant")) {
      // Every guard over constants that has a value was decided above: one left here has none.
      if (guards.length === 0 && constant !== undefined) {
        r.problem(f.at, "operand_domain", `the constant ${constant} is outside its membership`);
      }
    } else if (operandTime !== "call" && guardTimes.every((t) => t !== "call")) {
      implied.push(req);
    } else {
      call.push(req);
    }
  }

  // A constant node past the bound, where its guards hold, has no value; so whatever reads it is not checked below.
  for (const b of boundChecks({ syms: symDecls, rules: ruleDecls, requires: requiresDecls, accepts, yields })) {
    if (boundTime(b, times) !== "constant" || !b.guards.every((g) => constants.rel(g) === true)) continue;
    if (constants.pastBound(b.node)) r.problem(b.at, "bound", "the constant's value is past the bound, ±(2⁵³ − 1)");
  }

  // The written rules and the declared requirements over constants alone are checked here, and kept no further.
  // One that reads a sym outside its own membership is a consequence of that sym's problem, and is not reported.
  const clean = new CleanEvaluator(partial);
  const rules = ruleDecls.filter((rule) => {
    if (times.rel(rule.rel) !== "constant") return true;
    if (clean.rel(rule.rel) === false) r.problem(rule.at, "never_holds", "the rule over constants doesn't hold");
    return false;
  });
  const requires = requiresDecls.filter((q) => {
    if (times.term(q.term) !== "constant" || q.when.some((w) => times.rel(w) !== "constant")) return true;
    if (q.when.every((w) => clean.rel(w) === true)) {
      const v = clean.term(q.term);
      if (v !== undefined && !q.membership.contains(v)) {
        r.problem(q.at, "never_holds", `the constant ${v} is outside the declared membership`);
      }
    }
    return false;
  });

  if (r.problems.length > 0) return { ok: false, problems: sortProblems(r.problems) };
  const system: System = {
    params: paramDecls,
    variables: varDecls,
    syms: symDecls,
    rules,
    requires,
    accepts,
    yields,
    implied: implied.sort(byAt),
    call: call.sort(byAt),
  };
  return { ok: true, resolved: { system, instances: givens.instances, invocations: givens.invocations } };
}

/** Checks the instances and the invocations against the contract's parameters and shapes. */
function resolveGivens(
  tree: CaseTree,
  r: Resolver,
): { instances: InstanceGiven[] | undefined; invocations: InvocationGiven[] } {
  const c = tree.contract;
  const paramNames = new Set((c.params ?? []).map((p) => p.name));
  const hasParams = c.params !== undefined;
  const instances = tree.instances;
  if (hasParams !== (instances !== undefined)) {
    r.problem(keyPath(CASE, "instances"), "given_mismatch", "instances are given exactly when the contract has params");
  }
  const instanceNames = new Set<string>();
  const resolvedInstances: InstanceGiven[] = [];
  // An instance's problems are its own: read's, which leave it unresolved, or else those found here.
  for (const inst of instances ?? []) {
    instanceNames.add(inst.name);
    const written = inst.value;
    if (!written.ok) {
      resolvedInstances.push({ kind: "invalid", name: inst.name, at: inst.at, problems: written.problems });
      continue;
    }
    const own: Problem[] = [];
    const values = new Map<string, At<Rat>>();
    for (const v of written.values) {
      if (!paramNames.has(v.name)) {
        own.push({ at: v.at, code: "given_mismatch", message: `'${v.name}' is not a parameter` });
      } else if (!values.has(v.name)) values.set(v.name, v.value);
    }
    if ([...paramNames].some((p) => !values.has(p))) {
      own.push({ at: inst.at, code: "given_mismatch", message: "the instance doesn't give every parameter" });
    }
    resolvedInstances.push(
      own.length > 0
        ? { kind: "invalid", name: inst.name, at: inst.at, problems: sortProblems(own) }
        : { kind: "values", name: inst.name, at: inst.at, values },
    );
  }

  const accepted = new Map(c.accepts.map((s) => [s.name, s.value.length]));
  const yielded = new Set(c.yields.map((s) => s.name));
  const invocations: InvocationGiven[] = [];
  for (const inv of tree.invocations) {
    const i = inv.value;
    if (i.instance !== undefined) {
      if (instances === undefined) {
        r.problem(i.instance.at, "given_mismatch", "the case has no instances");
      } else if (!instanceNames.has(i.instance.value)) {
        r.problem(i.instance.at, "unknown_name", `'${i.instance.value}' is not an instance`);
      }
    } else if (instances !== undefined) {
      r.problem(inv.at, "given_mismatch", "the invocation names no instance");
    }
    const shapes = new Map<string, readonly At<Rat>[]>();
    for (const s of i.shapes) {
      const dims = accepted.get(s.name);
      if (yielded.has(s.name)) r.problem(s.at, "given_mismatch", `'${s.name}' is a yielded shape`);
      else if (dims === undefined) r.problem(s.at, "unknown_name", `'${s.name}' is not a shape`);
      else if (dims !== s.value.length) r.problem(s.at, "given_mismatch", `'${s.name}' has ${dims} dims`);
      else shapes.set(s.name, s.value);
    }
    if ([...accepted.keys()].some((name) => !i.shapes.some((s) => s.name === name))) {
      r.problem(inv.at, "given_mismatch", "the invocation doesn't give every accepted shape");
    }
    invocations.push({ name: inv.name, at: inv.at, instance: i.instance?.value, shapes });
  }
  return { instances: instances === undefined ? undefined : resolvedInstances, invocations };
}

/**
 * Evaluates over constants alone, where a sym outside its own declared membership has no value, nor has a term that
 * reads one: its value is tainted by the sym's `operand_domain`, so a check that reads it is a consequence.
 */
class CleanEvaluator extends Evaluator {
  private readonly decls: Pick<System, "syms">;

  constructor(system: Pick<System, "syms">) {
    super(system, CONSTANTS_ONLY);
    this.decls = system;
  }

  override sym(name: string): Rat | undefined {
    const v = super.sym(name);
    const membership = this.decls.syms.find((s) => s.name === name)?.membership;
    return v !== undefined && membership !== undefined && !membership.contains(v) ? undefined : v;
  }
}
