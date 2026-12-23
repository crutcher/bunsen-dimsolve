/**
 * Stage 7, invoke (spec/stages.md): a {@link ProcessInstance} and the accepted shapes' values to a
 * {@link ProcessSolution}, or a rejection with the reference report.
 *
 * Invoke runs the reference determination: each variable from its defining equation, by the way down from the side
 * that holds it (invert.ts), or from its block, by exact elimination (elimination.ts), each sym from its definition,
 * each yielded dim from its expression, and every other equation as a check. A block's variables read every value
 * its equations read: they are tainted when any is, when a divisor in a coefficient is 0, a `membership` failure at
 * the divisor, and when the block is singular, a `determinacy` failure at its first equation, with no value. Each value is **clean** or **tainted**: tainted
 * when it fails its own membership, when an operand of its operator fails a requirement, when it is past the bound, or
 * when it reads a tainted value; a variable is tainted too when its inversion fails a requirement checked at the call,
 * a `membership` failure at the operand, or at the quotient. A rejection reports every failure on the boundary, the failures that read only clean
 * values, and no other. That set doesn't depend on the order of evaluation, so this implementation guarantees
 * `diagnostics`: its reports are the reference's.
 *
 * @module
 */
import { blockLinear, type LinearOps } from "./affine.js";
import { type Binding, type Block, firstPath } from "./determine.js";
import { solve } from "./elimination.js";
import { apply, failedOperand, holds, OPERAND_REQUIREMENTS } from "./evaluate.js";
import type { ProcessInstance } from "./instantiate.js";
import { invertStep, requirementAt, stepRequirements } from "./invert.js";
import { Membership } from "./membership.js";
import { compareText, type Path } from "./path.js";
import { Rat } from "./rational.js";
import type { Rel, Term } from "./system.js";

/** A check that failed at a call (spec/format.md, An invocation's outcome). */
export interface Failure {
  /**
   * What failed. L0 and L1 give `membership`, an inversion's requirement among them, `equality`, and `bound`, a value
   * past the bound, with no value; L2 gives `determinacy`, a block singular at the call, with no value; `rule` is a
   * comparison rule's, from L4.
   */
  readonly check: "membership" | "equality" | "rule" | "determinacy" | "bound";
  /** The path of the constraint that failed. */
  readonly at: Path;
  /** The value that failed it, if the check has one. */
  readonly value: Rat | undefined;
}

/** What an accepted invocation gives: the witness, and every shape, evaluated. */
export interface ProcessSolution {
  /** Each determined variable's value, in the order written. */
  readonly witness: ReadonlyMap<string, Rat>;
  /** Every shape's dims: the accepted shapes as given, then the yielded ones, in the order written. */
  readonly shapes: ReadonlyMap<string, readonly Rat[]>;
}

/** An invocation's outcome. */
export type InvocationOutcome =
  | { readonly outcome: "accepted"; readonly solution: ProcessSolution }
  | { readonly outcome: "rejected"; readonly failures: readonly Failure[] };

/** A value, with whether it is tainted. A term with no value is always tainted. */
interface Val {
  readonly value: Rat | undefined;
  readonly tainted: boolean;
}

const TAINTED: Val = { value: undefined, tainted: true };

/** Orders failures as a result does: by `at`, then `check`, then `value`, with no value first. */
function compareFailures(a: Failure, b: Failure): number {
  const byValue = (x: Rat | undefined, y: Rat | undefined) =>
    x === undefined ? (y === undefined ? 0 : -1) : y === undefined ? 1 : x.compare(y);
  return compareText(a.at, b.at) || compareText(a.check, b.check) || byValue(a.value, b.value);
}

class Run {
  readonly failures: Failure[] = [];
  private readonly terms = new Map<Path, Val>();
  private readonly vars = new Map<string, Val>();
  private readonly syms = new Map<string, Val>();
  private readonly givens = new Map<Path, Val>();
  private readonly solved = new Map<Block, ReadonlyMap<string, Val>>();
  private readonly instance: ProcessInstance;
  private readonly shapes: ReadonlyMap<string, readonly Rat[]>;
  private readonly bindingOf = new Map<string, Binding>();
  private readonly blockOf = new Map<string, Block>();

  constructor(instance: ProcessInstance, shapes: ReadonlyMap<string, readonly Rat[]>) {
    this.instance = instance;
    this.shapes = shapes;
    const d = instance.template.determination;
    if (d.outcome === "solvable") {
      for (const b of d.reference.bindings) this.bindingOf.set(b.variable, b);
      for (const k of d.reference.blocks) for (const v of k.unknowns) this.blockOf.set(v, k);
    }
  }

  private get system() {
    return this.instance.template.system;
  }

  fail(check: Failure["check"], at: Path, value: Rat | undefined): void {
    this.failures.push({ check, at, value });
  }

  /** Checks a clean value against a membership; a failure is reported, and taints the value. */
  member(v: Val, m: Membership, at: Path): Val {
    if (v.tainted || v.value === undefined || m.contains(v.value)) return v;
    this.fail("membership", at, v.value);
    return { value: v.value, tainted: true };
  }

  /** A given dim of an accepted shape: an input, checked against the implicit membership of dims. */
  given(shape: string, index: number, at: Path): Val {
    const known = this.givens.get(at);
    if (known !== undefined) return known;
    const value = this.shapes.get(shape)?.[index];
    const v = value === undefined ? TAINTED : this.member({ value, tainted: false }, Membership.INT_GE_1, at);
    this.givens.set(at, v);
    return v;
  }

  variable(name: string): Val {
    const known = this.vars.get(name);
    if (known !== undefined) return known;
    const binding = this.bindingOf.get(name);
    const block = this.blockOf.get(name);
    const decl = this.system.variables.find((v) => v.name === name);
    let v: Val =
      binding !== undefined
        ? this.inverted(binding)
        : block !== undefined
          ? (this.block(block).get(name) ?? TAINTED)
          : TAINTED;
    if (decl !== undefined) v = this.member(v, decl.membership, decl.at);
    this.vars.set(name, v);
    return v;
  }

  /**
   * A variable's value from its defining equation: the value its side must take, then each step of the way down
   * to it (invert.ts). It reads the other side and every other operand on the way. A step whose requirements fail
   * reports each that reads only clean values, and the variable has no value; so does a value past the bound, at
   * its node: the step's child, or the variable's `for_some` entry.
   */
  private inverted(b: Binding): Val {
    let cur =
      b.source.kind === "given" ? this.given(b.source.shape, b.source.index, b.source.at) : this.term(b.source.term);
    const steps = b.way.steps;
    for (const [k, step] of steps.entries()) {
      if (cur.value === undefined) return TAINTED;
      const others = step.node.args.map((a, j) => (j === step.index ? cur : this.term(a)));
      let failed = false;
      for (const r of stepRequirements(step)) {
        const operand = r.kind === "quotient" ? cur : others[r.index];
        if (operand?.value === undefined || !operand.value.isZero()) continue;
        failed = true;
        if (!operand.tainted) this.fail("membership", requirementAt(step, r), operand.value);
      }
      if (failed) return TAINTED;
      const values = others.map((o) => o.value);
      if (values.some((x) => x === undefined)) return TAINTED;
      const value = invertStep(step.node.op, step.index, cur.value, values as Rat[]);
      if (value === undefined) return TAINTED;
      const tainted = others.some((o) => o.tainted);
      if (!value.isBounded()) {
        const child = steps[k + 1]?.node.at ?? this.system.variables.find((v) => v.name === b.variable)?.at;
        if (!tainted && child !== undefined) this.fail("bound", child, undefined);
        return TAINTED;
      }
      cur = { value, tainted };
    }
    return cur;
  }

  /**
   * A block's variables, by exact elimination over the values its equations read: their coefficients and rests
   * (affine.ts), the given dims and the values bound before it. Each is tainted when any value the block reads is,
   * and has none when one has none, when a divisor in a coefficient is 0, which fails as `membership` at the
   * divisor, or when the block is singular, which fails as `determinacy` at its first equation. A value past the bound
   * fails as `bound` at the variable.
   */
  private block(k: Block): ReadonlyMap<string, Val> {
    const known = this.solved.get(k);
    if (known !== undefined) return known;
    const none = new Map(k.unknowns.map((v) => [v, TAINTED]));
    this.solved.set(k, none);
    const ops: LinearOps<Val> = {
      constant: (value) => ({ value, tainted: false }),
      leaf: (t) => {
        const v = this.term(t);
        return v.value === undefined ? undefined : v;
      },
      add: (a, b) => ({ value: (a.value as Rat).add(b.value as Rat), tainted: a.tainted || b.tainted }),
      neg: (a) => ({ value: (a.value as Rat).neg(), tainted: a.tainted }),
      mul: (a, b) => ({ value: (a.value as Rat).mul(b.value as Rat), tainted: a.tainted || b.tainted }),
      invert: (d, divisor) => {
        const value = Rat.ONE.div(d.value as Rat);
        if (value === undefined && !d.tainted) this.fail("membership", divisor.at, d.value);
        return value === undefined ? undefined : { value, tainted: d.tainted };
      },
    };
    const rows = blockLinear(this.system, k, ops, (e) => {
      if (e.kind !== "dim") return { value: Rat.ZERO, tainted: false };
      const g = this.given(e.shape, e.index, e.at);
      return g.value === undefined ? undefined : g;
    });
    if (rows === undefined) return none;
    const tainted = rows.some((r) => r.rest.tainted || [...r.coefs.values()].some((c) => c.tainted));
    const zero: Val = { value: Rat.ZERO, tainted: false };
    const matrix = rows.map((r) => k.unknowns.map((v) => (r.coefs.get(v) ?? zero).value as Rat));
    const values = solve(
      matrix,
      rows.map((r) => (r.rest.value as Rat).neg()),
    );
    if (values === undefined) {
      if (!tainted) this.fail("determinacy", firstPath(k), undefined);
      return none;
    }
    const out = new Map<string, Val>();
    k.unknowns.forEach((name, i) => {
      const value = values[i] as Rat;
      if (value.isBounded()) out.set(name, { value, tainted });
      else {
        const at = this.system.variables.find((v) => v.name === name)?.at;
        if (!tainted && at !== undefined) this.fail("bound", at, undefined);
        out.set(name, TAINTED);
      }
    });
    this.solved.set(k, out);
    return out;
  }

  sym(name: string): Val {
    const known = this.syms.get(name);
    if (known !== undefined) return known;
    const decl = this.system.syms.find((s) => s.name === name);
    let v = decl === undefined ? TAINTED : this.term(decl.def);
    if (decl?.membership !== undefined) v = this.member(v, decl.membership, decl.at);
    this.syms.set(name, v);
    return v;
  }

  term(t: Term): Val {
    const known = this.terms.get(t.at);
    if (known !== undefined) return known;
    const v = this.compute(t);
    this.terms.set(t.at, v);
    return v;
  }

  private compute(t: Term): Val {
    switch (t.kind) {
      case "const":
        return { value: t.value, tainted: false };
      case "param": {
        const value = this.instance.params.get(t.name);
        return value === undefined ? TAINTED : { value, tainted: false };
      }
      case "var":
        return this.variable(t.name);
      case "sym":
        return this.sym(t.name);
      case "op": {
        const args = t.args.map((a) => this.term(a));
        const values = args.map((a) => a.value);
        const tainted = args.some((a) => a.tainted);
        // A requirement is checked when its operand, and what decides whether it applies, have values, whether or
        // not the other operands do. A failed one taints the operator's value, not the operand's; it is on the
        // boundary when the values it reads are clean.
        const failed = failedOperand(t.op, values as Rat[]);
        if (failed !== undefined) {
          const reads = OPERAND_REQUIREMENTS[t.op].some((r) => r.index === failed && r.whenExponentNegative)
            ? [args[failed], args[1]]
            : [args[failed]];
          const v = values[failed];
          if (v !== undefined && reads.every((a) => a !== undefined && !a.tainted))
            this.fail("membership", t.args[failed]?.at ?? t.at, v);
          return TAINTED;
        }
        if (values.some((v) => v === undefined)) return TAINTED;
        const vs = values as Rat[];
        const applied = apply(t.op, vs);
        if (applied.kind === "operand") return TAINTED;
        if (applied.kind === "bound") {
          // A value past the bound is no value: on the boundary when the operands it is computed from are clean.
          if (!tainted) this.fail("bound", t.at, undefined);
          return TAINTED;
        }
        return { value: applied.value, tainted };
      }
      case "if": {
        const c = this.rel(t.cond);
        if (c.holds === undefined) return TAINTED;
        const branch = this.term(c.holds ? t.then : t.else);
        return { value: branch.value, tainted: branch.tainted || c.tainted };
      }
    }
  }

  rel(r: Rel): { holds: boolean | undefined; tainted: boolean; rhs: Val } {
    const a = this.term(r.lhs);
    const b = this.term(r.rhs);
    const tainted = a.tainted || b.tainted;
    if (a.value === undefined || b.value === undefined) return { holds: undefined, tainted: true, rhs: b };
    return { holds: holds(r.rel, a.value, b.value), tainted, rhs: b };
  }

  /** Runs every assignment and check of the reference determination. */
  all(): void {
    const s = this.system;
    const d = this.instance.template.determination;
    if (d.outcome !== "solvable") return;
    const defining = new Set([
      ...d.reference.bindings.map((b) => b.at),
      ...d.reference.blocks.flatMap((k) => k.equations.map((e) => e.at)),
    ]);
    for (const v of s.variables) this.variable(v.name);
    // A block's equations hold, and are no checks; every node in them takes its value forward, and meets the bound.
    for (const k of d.reference.blocks) {
      for (const e of k.equations) for (const side of e.kind === "dim" ? [e.expr] : [e.lhs, e.rhs]) this.term(side);
    }
    for (const sym of s.syms) this.sym(sym.name);
    for (const shape of s.accepts) {
      shape.dims.forEach((dim, i) => {
        const g = this.given(shape.name, i, dim.at);
        if (defining.has(dim.at)) return;
        const e = this.term(dim);
        if (e.value !== undefined && g.value !== undefined && !e.tainted && !g.tainted && !e.value.equals(g.value)) {
          this.fail("equality", dim.at, e.value);
        }
      });
    }
    for (const shape of s.yields)
      for (const dim of shape.dims) this.member(this.term(dim), Membership.INT_GE_1, dim.at);
    const signatureRules = new Set(this.instance.template.signature.rules);
    for (const rule of s.rules) {
      if (defining.has(rule.at) || signatureRules.has(rule.name)) continue;
      const r = this.rel(rule.rel);
      if (r.holds !== false || r.tainted) continue;
      if (rule.rel.rel === "=") this.fail("equality", rule.at, r.rhs.value);
      else this.fail("rule", rule.at, undefined);
    }
    const signatureRequires = new Set(this.instance.template.signature.requires);
    for (const q of s.requires) {
      if (signatureRequires.has(q.name)) continue;
      let tainted = false;
      let applies = true;
      for (const w of q.when) {
        const r = this.rel(w);
        tainted ||= r.tainted;
        if (r.holds !== true) {
          applies = false;
          break;
        }
      }
      if (!applies) continue;
      const v = this.term(q.term);
      if (!tainted && !v.tainted && v.value !== undefined && !q.membership.contains(v.value)) {
        this.fail("membership", q.at, v.value);
      }
    }
  }

  solution(): ProcessSolution {
    const s = this.system;
    const witness = new Map<string, Rat>();
    for (const v of s.variables) {
      const value = this.variable(v.name).value;
      if (!v.latent && value !== undefined) witness.set(v.name, value);
    }
    const shapes = new Map<string, readonly Rat[]>();
    for (const shape of s.accepts) shapes.set(shape.name, this.shapes.get(shape.name) ?? []);
    for (const shape of s.yields) {
      shapes.set(
        shape.name,
        shape.dims.map((d) => this.term(d).value).filter((v): v is Rat => v !== undefined),
      );
    }
    return { witness, shapes };
  }
}

/**
 * Invokes an instance on the accepted shapes' values. The instance's template must be `solvable`.
 *
 * @example
 * ```ts
 * invoke(instance, new Map([["x", [Rat.of(2n), Rat.of(3n), Rat.of(6n)]]]));
 * // { outcome: "rejected", failures: [{ check: "equality", at: "contract.accepts.x[1]", value: 2 }] }
 * ```
 */
export function invoke(instance: ProcessInstance, shapes: ReadonlyMap<string, readonly Rat[]>): InvocationOutcome {
  const run = new Run(instance, shapes);
  run.all();
  if (run.failures.length === 0) return { outcome: "accepted", solution: run.solution() };
  const sorted = [...run.failures].sort(compareFailures);
  const failures = sorted.filter((f, i) => i === 0 || compareFailures(f, sorted[i - 1] as Failure) !== 0);
  return { outcome: "rejected", failures };
}
