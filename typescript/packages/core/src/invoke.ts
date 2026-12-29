/**
 * Stage 7, invoke (spec/stages.md): a {@link ProcessInstance} and the accepted shapes' values to a
 * {@link ProcessSolution}, or a rejection with the reference report.
 *
 * Invoke runs an instance's strategy section (strategy.ts) on the reference determination: each unknown from its
 * defining equation, by the way down from the side that holds it (invert.ts), or from its block, by exact
 * elimination (elimination.ts), or, for a block the section factored at instantiate, by its rests and the factor's
 * inverse, each sym from its definition,
 * each yielded dim from its expression, and every other equation as a check. A block's variables read every value
 * its equations read: they are tainted when any is, when a divisor in a coefficient is 0, a `membership` failure at
 * the divisor, and when the block is singular, a `determinacy` failure at its first equation, with no value. Each value is **clean** or **tainted**: tainted
 * when it fails its own membership, when an operand of its operator fails a requirement, when it is past the bound, or
 * when it reads a tainted value; a variable is tainted too when its inversion fails a requirement checked at the call,
 * a `membership` failure at the operand, or at the quotient, or when a power on the way down must take a value with no
 * exact root or log, an `inverse` failure at the power, with that value (spec/levels.md, L5). A rejection reports every failure on the boundary, the failures that read only clean
 * values, and no other.
 *
 * It runs on the determination's opened system (divisions.ts): a term of an opened division takes its value from
 * the division's quotient or remainder, once its divisor meets the operator's requirement. A division bound with its
 * dividend computes them forward, and a quotient past the bound fails as `bound` at the division's path. A quotient or
 * a remainder an equation or a block binds is checked against its range when it is bound (spec/levels.md, L3): a
 * quotient must be an integer, a remainder lie in `[0, c)`; a failure is `membership` at the first term that writes
 * it, with that term's value, or at the division's first term, with its own. A defining equation that defines nothing
 * is an `equality` check, with the value of its dividend. A node written nowhere, such as `c·k + m`, fails the bound at
 * its division's path. That set doesn't depend on the order of evaluation, so this implementation guarantees
 * `diagnostics`: its reports are the reference's.
 *
 * From L4, every case the instance keeps runs, each over its own opened system, in which each piecewise term it split
 * is its piece (spec/levels.md, L4). Its guards are checks: a false one, tainted or not, leaves the case not taken,
 * and is a `rule` failure at its piecewise term. A case **holds** when it is taken and none of its checks fails. A
 * failure on the boundary **refutes** its case, unless it is **undecided**: a `membership` failure of a requirement an
 * inversion adds beside its operator's own (another factor of a `$mul`, the numerator of a `$ratio` whose divisor holds
 * the unknown, a power's exponent or base); with the unknown in a `$ratio`'s divisor, a zero quotient at the step where
 * the numerator fails too; or a `determinacy` failure of a singular block. A case that doesn't hold is
 * refuted when it is not taken or a failure refutes it, and undecided otherwise. When one case holds and every other is
 * refuted, the call is accepted with its witness; when several hold, it is rejected with `determinacy` at the piecewise
 * term where the first two part, and when one holds and another is undecided, where it and the first undecided one
 * part; when none holds, with the failures that every taken case reports, or, when none is taken, that every case
 * reports; and, when none is shared, with one `cases` failure where those cases part, and a {@link CasesReport} of the
 * public variables the call fixes. A determination that splits nothing has one case, with no guards, and its outcome
 * is that case's.
 *
 * With `latent`, a case's sealed nodes read their syms (determine.ts, `Seal`): a node an accepted dim seals takes
 * the given value, and each sym's membership is its node's existence condition, so a value outside it is a
 * `membership` failure at the node's path, and taints what reads it. The equation that seals a node is no check.
 *
 * A `fast-reject` section stops each case at the first check that fails, whatever the taint of what it reads, and
 * gives a {@link BareRejection} unless exactly one case holds and every other is refuted: a case stopped at a failure
 * that doesn't refute it is run through, to tell. {@link invokeSection} gives a section's own outcome; {@link invoke} runs an instance's first
 * section, and runs a bare rejection again through the reference strategy, so that what it gives always has the
 * reference report.
 *
 * @module
 */
import { blockLinear, equationRest, type LinearOps } from "./affine.js";
import { type Binding, type Block, type DeterminedCase, type Equation, firstPath } from "./determine.js";
import { type OpenedDivision, type OpenedSystem, syntheticOwner } from "./divisions.js";
import { multiply, solve } from "./elimination.js";
import { apply, failedOperand, holds, OPERAND_REQUIREMENTS } from "./evaluate.js";
import type { ProcessInstance } from "./instantiate.js";
import { invertBounded, requirementAt, requirementMembership, stepRequirements } from "./invert.js";
import { Membership } from "./membership.js";
import { compareText, itemPath, type Path } from "./path.js";
import { Rat } from "./rational.js";
import { type Factor, type InstanceSection, REFERENCE_SECTION } from "./strategy.js";
import { partKey, partSign, type Rel, type Term } from "./system.js";

/** A check that failed at a call (spec/format.md, An invocation's outcome). */
export interface Failure {
  /**
   * What failed. L0 and L1 give `membership`, an inversion's requirement among them, `equality`, and `bound`, a value
   * past the bound, with no value; L2 gives `determinacy`, a block singular at the call, with no value; L3's are
   * `membership`, a quotient or a remainder out of its range, and `equality`, a defining equation; `rule` is a
   * comparison rule's, from L4, or a false guard's; and from L4, `determinacy` when several cases hold, or one holds
   * and another is undecided, and `cases` when none holds and no failure is shared; L5 gives `inverse`, a power that must take a value with no exact root
   * or log, with that value.
   */
  readonly check: "membership" | "equality" | "rule" | "determinacy" | "cases" | "inverse" | "bound";
  /** The path of the constraint that failed. */
  readonly at: Path;
  /** The value that failed it, if the check has one. */
  readonly value: Rat | undefined;
}

/** What an accepted invocation gives: the witness, and every shape, evaluated. */
export interface ProcessSolution {
  /** Each public variable's value, in the order written, and nothing else: no internal variable, even by name. */
  readonly witness: ReadonlyMap<string, Rat>;
  /** Every shape's dims: the accepted shapes as given, then the yielded ones, in the order written. */
  readonly shapes: ReadonlyMap<string, readonly Rat[]>;
}

/**
 * What a rejection with a `cases` failure gives beside it (spec/levels.md, L4): the public variables the call fixes,
 * over the cases taken.
 */
export interface CasesReport {
  /**
   * Each public variable whose clean values in the taken cases are one value, with that value, by name: none that an
   * undecided case leaves without a clean value, where it may take any value.
   */
  readonly forced: ReadonlyMap<string, Rat>;
  /** The public variables with a clean value in no taken case, and that no undecided case leaves without one, sorted. */
  readonly inadmissible: readonly string[];
}

/** An invocation's outcome, a rejection with its report: with a `cases` failure, and only then, its `cases`. */
export type InvocationOutcome =
  | { readonly outcome: "accepted"; readonly solution: ProcessSolution }
  | { readonly outcome: "rejected"; readonly failures: readonly Failure[]; readonly cases?: CasesReport };

/** A rejection with no report: what a fast strategy gives (spec/format.md, An invocation's outcome). */
export interface BareRejection {
  /** The outcome. */
  readonly outcome: "rejected";
  /** No failures. */
  readonly failures: undefined;
}

/** A strategy section's own outcome: accepted, rejected with its failures, or a bare rejection. */
export type SectionOutcome = InvocationOutcome | BareRejection;

/**
 * Whether a section's outcome is a bare rejection.
 *
 * @example
 * ```ts
 * isBare({ outcome: "rejected", failures: undefined }); // true
 * ```
 */
export function isBare(o: SectionOutcome): o is BareRejection {
  return o.outcome === "rejected" && o.failures === undefined;
}

/** How a block was solved at a call, for a {@link BlockTrace}. */
export type BlockSolve = "solved" | "no-value" | "singular" | "bound";

/** What became of one block at a call: whether it was factored, how it was solved, and whether it was tainted. */
export interface BlockTrace {
  /** The block. */
  readonly block: Block;
  /** Whether the section factored it at instantiate; else it was eliminated at the call. */
  readonly factored: boolean;
  /**
   * `solved`; `no-value`, when a value it reads has none; `singular`; or `bound`, when a variable's value is past
   * the bound.
   */
  readonly result: BlockSolve;
  /** Whether a value it reads is tainted. */
  readonly tainted: boolean;
}

/** Thrown by a run that stops at its first failure. */
class Stop {}

/** How a run runs: the blocks factored at instantiate, and whether it stops at the first failure. */
interface RunMode {
  readonly factors: ReadonlyMap<Block, Factor>;
  readonly stop: boolean;
  readonly trace: ((t: BlockTrace) => void) | undefined;
}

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
  private readonly divisionOf = new Map<string, OpenedDivision>();
  private readonly forward = new Map<Path, { quotient: Val; remainder: Val }>();
  private readonly forwardDivisions: ReadonlySet<Path>;
  private readonly mode: RunMode;
  private readonly system: OpenedSystem;
  private readonly case: DeterminedCase;
  /** Whether the case is taken: none of its guards is false of the values it computes. */
  taken = true;
  /**
   * Whether a failure on the boundary refutes the case: one that every solution in the case fails too, any but an
   * undecided one (spec/levels.md, L4). A run that stops sets it from the failure it stops at.
   */
  refuted = false;

  constructor(
    instance: ProcessInstance,
    c: DeterminedCase,
    shapes: ReadonlyMap<string, readonly Rat[]>,
    mode: RunMode,
  ) {
    this.instance = instance;
    this.case = c;
    this.shapes = shapes;
    this.mode = mode;
    this.system = c.opened;
    this.forwardDivisions = new Set(c.forward);
    for (const b of c.bindings) this.bindingOf.set(b.unknown, b);
    // A node an accepted dim seals takes the given value, by a binding of its own (spec/levels.md, `latent`).
    for (const s of c.sealed) if (s.given !== undefined) this.bindingOf.set(s.given.unknown, s.given);
    for (const k of c.blocks) for (const v of k.unknowns) this.blockOf.set(v, k);
    for (const k of this.system.divisions) {
      this.divisionOf.set(k.quotient, k);
      this.divisionOf.set(k.remainder, k);
    }
  }

  /**
   * The path a node past the bound fails at: its own, or, for a node of a division written nowhere, the division's
   * (divisions.ts, {@link syntheticPath}).
   */
  private boundAt(at: Path): Path {
    return syntheticOwner(at) ?? at;
  }

  /** The path an unknown past the bound fails at: a variable's `for_some` entry, or a part's division's path. */
  private unknownAt(key: string): Path | undefined {
    return this.system.variables.find((v) => v.name === key)?.at ?? this.divisionOf.get(key)?.at;
  }

  /**
   * A check that failed, `clean` when every value it reads is: it is on the boundary, and reported. On the boundary,
   * it refutes the case unless it is `undecided`: it says only that the case's way can't be followed (spec/levels.md,
   * L4). A run that stops at its first failure stops here, clean or not.
   */
  fail(clean: boolean, check: Failure["check"], at: Path, value: Rat | undefined, undecided = false): void {
    if (clean && !undecided) this.refuted = true;
    if (this.mode.stop) throw new Stop();
    if (clean) this.failures.push({ check, at, value });
  }

  /** Checks a value against a membership; a failure is reported when the value is clean, and taints it. */
  member(v: Val, m: Membership, at: Path): Val {
    if (v.value === undefined || m.contains(v.value)) return v;
    this.fail(!v.tainted, "membership", at, v.value);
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

  /**
   * An unknown's value, by its key: a variable from its binding or its block, checked against its membership; a
   * quotient or a remainder from its binding or its block, checked against its range, or, for a division bound with
   * its dividend, computed forward.
   */
  unknown(key: string): Val {
    const known = this.vars.get(key);
    if (known !== undefined) return known;
    const binding = this.bindingOf.get(key);
    const block = this.blockOf.get(key);
    const decl = this.system.variables.find((v) => v.name === key);
    const division = this.divisionOf.get(key);
    let v: Val =
      binding !== undefined
        ? this.inverted(binding)
        : block !== undefined
          ? (this.block(block).get(key) ?? TAINTED)
          : division !== undefined
            ? this.forwardParts(division)[key === division.quotient ? "quotient" : "remainder"]
            : TAINTED;
    if (decl !== undefined) v = this.member(v, decl.membership, decl.at);
    else if (division !== undefined && (binding !== undefined || block !== undefined)) v = this.range(division, key, v);
    this.vars.set(key, v);
    return v;
  }

  /**
   * A division's quotient and remainder, computed forward from its dividend and its divisor: bound with its dividend
   * (spec/levels.md, L3). Each reads the dividend and the divisor, not the other. One past the bound, a quotient
   * such as `[$div, 10¹³, 1/1000]`'s, or a remainder such as `[$mod, -16/3, 2⁵¹]`'s, fails as `bound` at the division's
   * path, once, and has no value; the other keeps its own.
   */
  private forwardParts(d: OpenedDivision): { quotient: Val; remainder: Val } {
    const known = this.forward.get(d.at);
    if (known !== undefined) return known;
    const none = { quotient: TAINTED, remainder: TAINTED };
    this.forward.set(d.at, none);
    const e = this.term(d.dividend);
    const c = this.term(d.divisor);
    if (e.value === undefined || c.value === undefined || c.value.sign() <= 0) return none;
    const tainted = e.tainted || c.tainted;
    const q = Rat.of((e.value.div(c.value) as Rat).floor());
    const r = e.value.sub(c.value.mul(q));
    // Each is a node of its own: one past the bound fails, once, and leaves the other its value.
    if (!q.isBounded() || !r.isBounded()) this.fail(!tainted, "bound", d.at, undefined);
    const out = {
      quotient: q.isBounded() ? { value: q, tainted } : TAINTED,
      remainder: r.isBounded() ? { value: r, tainted } : TAINTED,
    };
    this.forward.set(d.at, out);
    return out;
  }

  /**
   * Checks a quotient or a remainder that an equation or a block binds against its range (spec/levels.md, L3): a
   * quotient must be an integer, and a remainder lie in `[0, c)`. A failure is `membership` at the first term that
   * writes it, with that term's value, or, where none does, at the division's first term, with its own value; and
   * taints it.
   */
  private range(d: OpenedDivision, key: string, v: Val): Val {
    if (v.value === undefined) return v;
    if (key === d.quotient) {
      if (v.value.isInteger()) return v;
      const writer = d.terms.find((t) => t.op !== "$mod");
      this.fail(!v.tainted, "membership", writer?.at ?? d.at, writer?.op === "$ceil" ? v.value.neg() : v.value);
      return { value: v.value, tainted: true };
    }
    const c = this.term(d.divisor);
    if (c.value === undefined || (v.value.sign() >= 0 && v.value.compare(c.value) < 0)) return v;
    const writer = d.terms.find((t) => t.op === "$mod");
    this.fail(!v.tainted && !c.tainted, "membership", writer?.at ?? d.at, v.value);
    return { value: v.value, tainted: true };
  }

  /**
   * A variable's value from its defining equation: the value its side must take, then each step of the way down
   * to it (invert.ts). It reads the other side and every other operand on the way. A step whose requirements fail
   * reports each that reads only clean values, and the variable has no value; so does a power that must take a value
   * with no exact root or log, after its step's requirements, as `inverse` at the power; so does a value past the bound, at
   * its node: the step's child, or the variable's `for_some` entry; and so does a partial result of a `$add` or a `$mul`
   * past the bound on the way, at the operator's node.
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
        if (operand?.value === undefined || requirementMembership(r).contains(operand.value)) continue;
        // A requirement the inversion adds, beside its operator's own, is undecided: where it fails, the equation no
        // longer pins the unknown. A divisor's refutes, as forward evaluation fails it too; so does a zero quotient,
        // which no value of the unknown gives, unless the numerator failed at this step too: 0 / h is 0 for every h.
        const undecided = r.kind === "operand" || (r.kind === "quotient" && failed);
        failed = true;
        this.fail(!operand.tainted, "membership", requirementAt(step, r), operand.value, undecided);
      }
      if (failed) return TAINTED;
      const values = others.map((o) => o.value);
      if (values.some((x) => x === undefined)) return TAINTED;
      const inverted = invertBounded(step.node.op, step.index, cur.value, values as Rat[], step.sign);
      if (inverted.kind === "bound") {
        // A partial result past the bound, at its operator's node.
        this.fail(!inverted.reads.some((j) => others[j]?.tainted), "bound", this.boundAt(step.node.at), undefined);
        return TAINTED;
      }
      if (inverted.kind === "none") return TAINTED;
      const tainted = others.some((o) => o.tainted);
      if (inverted.kind === "inverse") {
        // No exact root or log: the power fails, with the value it had to take.
        this.fail(!tainted, "inverse", step.node.at, cur.value);
        return TAINTED;
      }
      const value = inverted.value;
      if (!value.isBounded()) {
        const next = steps[k + 1]?.node.at;
        const child = next === undefined ? this.unknownAt(b.unknown) : this.boundAt(next);
        if (child !== undefined) this.fail(!tainted, "bound", child, undefined);
        return TAINTED;
      }
      cur = { value, tainted };
    }
    return cur;
  }

  /**
   * A block's variables, by exact elimination over the values its equations read: their coefficients and rests
   * (affine.ts), the given dims and the values bound before it; or, for a block the section factored at instantiate,
   * from its rests alone and the factor's inverse. Each is tainted when any value the block reads is, and has none
   * when one has none, when a divisor in a coefficient is 0, which fails as `membership` at the divisor, or when the
   * block is singular, which fails as `determinacy` at its first equation. A value past the bound fails as `bound` at
   * the variable. A factored block's coefficients read only constants and parameters, which are clean, and are
   * nonzero where they divide, and it is nonsingular, so only its rests can taint it or leave it with no value.
   */
  private block(k: Block): ReadonlyMap<string, Val> {
    const known = this.solved.get(k);
    if (known !== undefined) return known;
    const none = new Map(k.unknowns.map((v) => [v, TAINTED]));
    this.solved.set(k, none);
    const f = this.mode.factors.get(k);
    const done = (result: BlockSolve, tainted: boolean) =>
      this.mode.trace?.({ block: k, factored: f !== undefined, result, tainted });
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
        if (value === undefined) this.fail(!d.tainted, "membership", divisor.at, d.value);
        return value === undefined ? undefined : { value, tainted: d.tainted };
      },
    };
    const given = (e: Equation): Val | undefined => {
      if (e.kind !== "dim") return { value: Rat.ZERO, tainted: false };
      const g = this.given(e.shape, e.index, e.at);
      return g.value === undefined ? undefined : g;
    };

    let values: Rat[] | undefined;
    let tainted: boolean;
    if (f !== undefined) {
      const scope = new Set(k.scope);
      const rests: Val[] = [];
      for (const e of k.equations) {
        const g = given(e);
        const r = g === undefined ? undefined : equationRest(this.system, e, scope, ops, g);
        if (r === undefined) {
          done("no-value", true);
          return none;
        }
        rests.push(r);
      }
      tainted = rests.some((r) => r.tainted);
      values = multiply(
        f.inverse,
        rests.map((r) => (r.value as Rat).neg()),
      );
    } else {
      const rows = blockLinear(this.system, k, ops, given);
      if (rows === undefined) {
        done("no-value", true);
        return none;
      }
      tainted = rows.some((r) => r.rest.tainted || [...r.coefs.values()].some((c) => c.tainted));
      const zero: Val = { value: Rat.ZERO, tainted: false };
      const matrix = rows.map((r) => k.unknowns.map((v) => (r.coefs.get(v) ?? zero).value as Rat));
      values = solve(
        matrix,
        rows.map((r) => (r.rest.value as Rat).neg()),
      );
      if (values === undefined) {
        // A singular block may have no solution or many: undecided.
        this.fail(!tainted, "determinacy", firstPath(k), undefined, true);
        done("singular", tainted);
        return none;
      }
    }
    const out = new Map<string, Val>();
    let past = false;
    k.unknowns.forEach((name, i) => {
      const value = (values as Rat[])[i] as Rat;
      if (value.isBounded()) out.set(name, { value, tainted });
      else {
        past = true;
        const at = this.unknownAt(name);
        if (at !== undefined) this.fail(!tainted, "bound", at, undefined);
        out.set(name, TAINTED);
      }
    });
    this.solved.set(k, out);
    done(past ? "bound" : "solved", tainted);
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
        return this.unknown(t.name);
      case "sym":
        return this.sym(t.name);
      case "part": {
        // A term of an opened division takes its value from the division's quotient or remainder (spec/stages.md,
        // invoke), once its divisor meets the operator's own requirement, where the term is evaluated.
        if (t.written !== undefined) {
          for (const r of OPERAND_REQUIREMENTS[t.written.op]) {
            const operand = t.written.args[r.index] as Term;
            const c = this.term(operand);
            if (c.value === undefined) return TAINTED;
            if (!r.membership.contains(c.value)) {
              this.fail(!c.tainted, "membership", operand.at, c.value);
              return TAINTED;
            }
          }
        }
        const v = this.unknown(partKey(t.part, t.division));
        return partSign(t) < 0 && v.value !== undefined ? { value: v.value.neg(), tainted: v.tainted } : v;
      }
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
          const clean = reads.every((a) => a !== undefined && !a.tainted);
          if (v !== undefined) this.fail(clean, "membership", t.args[failed]?.at ?? t.at, v);
          return TAINTED;
        }
        if (values.some((v) => v === undefined)) return TAINTED;
        const vs = values as Rat[];
        const applied = apply(t.op, vs);
        if (applied.kind === "operand") return TAINTED;
        if (applied.kind === "bound") {
          // A value past the bound, the result or a partial one, is no value: on the boundary when the operands it is
          // computed from are clean.
          const reads = args.slice(0, applied.reads);
          this.fail(!reads.some((a) => a.tainted), "bound", this.boundAt(t.at), undefined);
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

  /** Runs every assignment and check of the case: its guards among them. */
  all(): void {
    const s = this.system;
    const c = this.case;
    // A false guard leaves the case not taken, tainted or not, and is a `rule` failure at its piecewise term. A guard
    // with a side that has no value doesn't decide.
    for (const g of c.guards) {
      const r = this.rel(g.check);
      if (r.holds !== false) continue;
      this.taken = false;
      this.fail(!r.tainted, "rule", g.term, undefined);
    }
    const defining = new Set([
      ...c.bindings.map((b) => b.at),
      ...c.blocks.flatMap((k) => k.equations.map((e) => e.at)),
      ...c.sealed.map((s) => s.at),
    ]);
    for (const v of s.variables) this.unknown(v.name);
    // A quotient or a remainder an equation or a block binds is checked against its range, whatever reads it.
    for (const k of s.divisions) {
      if (this.forwardDivisions.has(k.at)) continue;
      this.unknown(k.quotient);
      this.unknown(k.remainder);
    }
    // A block's equations hold, and are no checks; every node in them takes its value forward, and meets the bound.
    for (const k of c.blocks) {
      for (const e of k.equations) for (const side of e.kind === "dim" ? [e.expr] : [e.lhs, e.rhs]) this.term(side);
    }
    // A defining equation that defines nothing is checked, with the value of its dividend; one of a division bound
    // with its dividend holds.
    for (const k of s.divisions) {
      if (this.forwardDivisions.has(k.at) || defining.has(k.equation)) continue;
      const e = this.term(k.dividend);
      const rest = this.term(k.rest);
      if (e.value !== undefined && rest.value !== undefined && !e.value.equals(rest.value)) {
        this.fail(!e.tainted && !rest.tainted, "equality", k.equation, e.value);
      }
    }
    for (const sym of s.syms) this.sym(sym.name);
    for (const shape of s.accepts) {
      // A dim's path is its own, though a split may have made its expression a piece, at the piece's path.
      shape.dims.forEach((dim, i) => {
        const at = itemPath(shape.at, i);
        const g = this.given(shape.name, i, at);
        if (defining.has(at)) return;
        const e = this.term(dim);
        if (e.value !== undefined && g.value !== undefined && !e.value.equals(g.value)) {
          this.fail(!e.tainted && !g.tainted, "equality", at, e.value);
        }
      });
    }
    for (const shape of s.yields) {
      for (const [i, dim] of shape.dims.entries())
        this.member(this.term(dim), Membership.INT_GE_1, itemPath(shape.at, i));
    }
    const signatureRules = new Set(this.instance.template.signature.rules);
    for (const rule of s.rules) {
      if (defining.has(rule.at) || signatureRules.has(rule.name)) continue;
      const r = this.rel(rule.rel);
      if (r.holds !== false) continue;
      if (rule.rel.rel === "$eq") this.fail(!r.tainted, "equality", rule.at, r.rhs.value);
      else this.fail(!r.tainted, "rule", rule.at, undefined);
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
      if (v.value !== undefined && !q.membership.contains(v.value)) {
        this.fail(!tainted && !v.tainted, "membership", q.at, v.value);
      }
    }
  }

  /** A public variable's value, when it is clean. */
  clean(name: string): Rat | undefined {
    const v = this.unknown(name);
    return v.tainted ? undefined : v.value;
  }

  solution(): ProcessSolution {
    const s = this.system;
    const witness = new Map<string, Rat>();
    for (const v of s.variables) {
      const value = this.unknown(v.name).value;
      if (v.witness === "public" && value !== undefined) witness.set(v.name, value);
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

/** What one case's run gave: whether it was taken, whether it stopped, and its failures on the boundary. */
interface CaseRun {
  readonly case: DeterminedCase;
  readonly run: Run;
  /** Whether a run that stops at its first failure stopped. */
  readonly stopped: boolean;
  /** Its failures on the boundary, ordered as a result orders them, each once. */
  readonly failures: readonly Failure[];
}

/** Whether a case holds: it is taken, and none of its checks fails. */
function holdsIn(r: CaseRun): boolean {
  return !r.stopped && r.run.taken && r.failures.length === 0;
}

/**
 * What a case comes to at a call (spec/levels.md, L4): it **holds**; it is **refuted**, when it is not taken or a
 * failure on its boundary refutes it, so that no solution lies in it; or it is **undecided**, when it is taken and
 * every failure on its boundary is undecided, so that it may hold a solution its way didn't reach. A run that stopped
 * at a failure that doesn't refute it is undecided here, though running it through may refute it.
 */
type Verdict = "holds" | "refuted" | "undecided";

function verdictOf(r: CaseRun): Verdict {
  if (holdsIn(r)) return "holds";
  return !r.run.taken || r.run.refuted ? "refuted" : "undecided";
}

/** Runs one case, every assignment and check of it, or up to its first failure in a run that stops. */
function runCase(
  instance: ProcessInstance,
  c: DeterminedCase,
  shapes: ReadonlyMap<string, readonly Rat[]>,
  mode: RunMode,
): CaseRun {
  const run = new Run(instance, c, shapes, mode);
  try {
    run.all();
  } catch (e) {
    if (e instanceof Stop) return { case: c, run, stopped: true, failures: [] };
    throw e;
  }
  const sorted = [...run.failures].sort(compareFailures);
  const failures = sorted.filter((f, i) => i === 0 || compareFailures(f, sorted[i - 1] as Failure) !== 0);
  return { case: c, run, stopped: false, failures };
}

/** A failure's key, for comparing failures across cases: its check, `at` and value. */
function failureKey(f: Failure): string {
  return `${f.check} ${f.at} ${f.value?.toString() ?? ""}`;
}

/**
 * The piecewise term at which a set of cases part: that of the first split, in split order, whose pieces differ among
 * them. The cases form a tree, so they agree on every split before it, and that split is one term.
 */
function partingTerm(cases: readonly DeterminedCase[]): Path {
  const [first, ...rest] = cases;
  if (first === undefined) return "";
  for (const [i, choice] of first.choices.entries()) {
    if (rest.some((c) => c.choices[i]?.piece !== choice.piece)) return choice.term;
  }
  return first.choices[0]?.term ?? "";
}

/**
 * Combines the runs of every case of an instance, in case order, into the invocation's outcome (spec/levels.md,
 * L4): accepted when one case holds and every other is refuted, with its witness; rejected with `determinacy` at the
 * term where the first two that hold part, when several do, or where the one that holds and the first undecided one
 * part; otherwise with the failures that every taken case reports, or, when no case is taken, that every case
 * reports; or, when none is shared, with one `cases` failure at the term where those cases part, and what the call
 * fixes.
 */
function combine(runs: readonly CaseRun[]): InvocationOutcome {
  const verdicts = runs.map(verdictOf);
  const held = runs.filter((_, i) => verdicts[i] === "holds");
  const [one, two] = held;
  const undecided = runs.find((_, i) => verdicts[i] === "undecided");
  if (one !== undefined) {
    // Several hold, or one holds and another may: the solve can't show that the witness is the only one.
    const other = two ?? undecided;
    if (other === undefined) return { outcome: "accepted", solution: one.run.solution() };
    return {
      outcome: "rejected",
      failures: [{ check: "determinacy", at: partingTerm([one.case, other.case]), value: undefined }],
    };
  }
  const taken = runs.filter((r) => r.run.taken);
  const among = taken.length > 0 ? taken : runs;
  const [head, ...others] = among;
  const shared = (head?.failures ?? []).filter((f) =>
    others.every((r) => r.failures.some((g) => failureKey(g) === failureKey(f))),
  );
  if (shared.length > 0) return { outcome: "rejected", failures: shared };
  // A variable's value in any solution is among its clean values in the taken cases, or any value where an undecided
  // case leaves it without one: then it is neither forced nor inadmissible.
  const forced = new Map<string, Rat>();
  const inadmissible: string[] = [];
  const publics = (runs[0]?.case.opened.variables ?? []).filter((v) => v.witness === "public");
  for (const v of [...publics].sort((a, b) => compareText(a.name, b.name))) {
    if (taken.length === 0) break;
    if (runs.some((r, i) => verdicts[i] === "undecided" && r.run.clean(v.name) === undefined)) continue;
    const values: Rat[] = [];
    for (const r of taken) {
      const x = r.run.clean(v.name);
      if (x !== undefined && !values.some((y) => y.equals(x))) values.push(x);
    }
    const [only, second] = values;
    if (only === undefined) inadmissible.push(v.name);
    else if (second === undefined) forced.set(v.name, only);
  }
  return {
    outcome: "rejected",
    failures: [{ check: "cases", at: partingTerm(among.map((r) => r.case)), value: undefined }],
    cases: { forced, inadmissible },
  };
}

/**
 * Runs one strategy section of an instance on the accepted shapes' values, and gives the section's own outcome:
 * every case of the instance runs, and a `fast-reject` section, which stops each case at its first failure, gives a
 * {@link BareRejection} for a call unless exactly one case holds and every other is refuted. `trace`, when given, hears what became of each
 * block. The instance's template must be `solvable`.
 *
 * @example
 * ```ts
 * const fast = instance.sections.find((s) => s.strategy === "fast-reject");
 * invokeSection(instance, fast, new Map([["x", [Rat.of(2n), Rat.of(3n), Rat.of(6n)]]]));
 * // { outcome: "rejected", failures: undefined }
 * invokeSection(instance, REFERENCE_SECTION, shapes);
 * // { outcome: "rejected", failures: [{ check: "equality", at: "accepts.x[1]", value: 2 }] }
 * ```
 */
export function invokeSection(
  instance: ProcessInstance,
  section: InstanceSection,
  shapes: ReadonlyMap<string, readonly Rat[]>,
  trace?: (t: BlockTrace) => void,
): SectionOutcome {
  const factors = section.strategy === "reference" ? new Map<Block, Factor>() : section.plan.factors;
  const stop = section.strategy === "fast-reject";
  const runs = instance.cases.map((c) => runCase(instance, c, shapes, { factors, stop, trace }));
  if (!stop) return combine(runs);
  const bare: BareRejection = { outcome: "rejected", failures: undefined };
  const [one, two] = runs.filter(holdsIn);
  if (one === undefined || two !== undefined) return bare;
  // One case holds: the call is accepted when every other is refuted. A case stopped at a failure that doesn't
  // refute it, an undecided one or a tainted one, is run through, to tell.
  for (const r of runs) {
    if (r === one || verdictOf(r) === "refuted") continue;
    const through = runCase(instance, r.case, shapes, { factors, stop: false, trace: undefined });
    if (verdictOf(through) !== "refuted") return bare;
  }
  return { outcome: "accepted", solution: one.run.solution() };
}

/**
 * Invokes an instance on the accepted shapes' values, by its first strategy section, or by the reference strategy
 * when it has none. A bare rejection is run again through the reference strategy, which every solvable contract's
 * instance can run, so the rejection has the reference report: this is where this implementation's `diagnostics`
 * guarantee is kept. The instance's template must be `solvable`.
 *
 * @example
 * ```ts
 * invoke(instance, new Map([["x", [Rat.of(2n), Rat.of(3n), Rat.of(6n)]]]));
 * // { outcome: "rejected", failures: [{ check: "equality", at: "accepts.x[1]", value: 2 }] }
 * ```
 */
export function invoke(instance: ProcessInstance, shapes: ReadonlyMap<string, readonly Rat[]>): InvocationOutcome {
  const o = invokeSection(instance, instance.sections[0] ?? REFERENCE_SECTION, shapes);
  return isBare(o) ? reportByReference(instance, shapes) : o;
}

/**
 * The reference strategy's outcome for a call: what a bare rejection is run again through, to give its report.
 *
 * @example
 * ```ts
 * reportByReference(instance, shapes);
 * // { outcome: "rejected", failures: [{ check: "equality", at: "accepts.x[1]", value: 2 }] }
 * ```
 */
export function reportByReference(
  instance: ProcessInstance,
  shapes: ReadonlyMap<string, readonly Rat[]>,
): InvocationOutcome {
  const o = invokeSection(instance, REFERENCE_SECTION, shapes);
  if (isBare(o)) throw new Error("the reference strategy gives no bare rejection");
  return o;
}
