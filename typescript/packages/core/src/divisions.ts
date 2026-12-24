/**
 * The system's compound terms, and its opened divisions (spec/levels.md, L3), which resolve gives at every level;
 * and the **opened system**, in which every term of an opened division reads its quotient or its remainder.
 *
 * A **division** divides a dividend by a divisor: `[$div, e, c]` and `[$mod, e, c]` divide `e` by `c`, `[$floor, e]` divides
 * `e` by 1, and `[$ceil, e]` divides `[$neg, e]` by 1. Terms whose dividends print the same, and whose divisors do too,
 * are of one division, at its **first term**, the first in path order. A division is **opened** when its dividend
 * reads a variable and its divisor reads none. Its **defining equation**, `e = c·k + m`, is at the path of its first
 * term's first argument (`.$div[0]`, `.$mod[0]`, `.$floor[0]` or `.$ceil[0]`). Opening changes no value: a division's
 * quotient and remainder are bound with its dividend at every level, so below L3 each defining equation holds, and
 * defines nothing.
 *
 * {@link openSystem} gives the system determine and the later stages solve: each term of an opened division is a
 * part ({@link Term}), which reads its division's quotient or remainder, an {@link Unknown} beside the variables, and
 * each {@link OpenedDivision} has its defining equation's sides. A side that is not written, `c·k + m`, or the
 * negation a `$ceil`'s division divides, is made of nodes at {@link syntheticPath}s, which no written path can be.
 *
 * @module
 */
import { compareText, type Path, termPath } from "./path.js";
import { Rat } from "./rational.js";
import {
  type DivisionPart,
  type OpTerm,
  partKey,
  printTerm,
  type Rel,
  readsVariables,
  type System,
  type Term,
} from "./system.js";

/**
 * Every compound term of a system, an operator applied, by path, in path order: those of the syms' definitions,
 * the accepted dims, the written rules' sides, the declared requirements' terms and their guards' sides, and the
 * yielded dims, an `$if`'s relation's sides among them.
 *
 * @example
 * ```ts
 * [...systemTerms(system).keys()]; // ["accepts.x[2]", "let.twice_n", …]
 * ```
 */
export function systemTerms(s: System): Map<Path, Term> {
  const found = new Map<Path, Term>();
  const visit = (t: Term): void => {
    if (t.kind === "op") {
      found.set(t.at, t);
      for (const a of t.args) visit(a);
    } else if (t.kind === "if") {
      found.set(t.at, t);
      for (const u of [t.cond.lhs, t.cond.rhs, t.then, t.else]) visit(u);
    }
  };
  for (const sym of s.syms) visit(sym.def);
  for (const shape of s.accepts) for (const d of shape.dims) visit(d);
  for (const r of s.rules) for (const side of [r.rel.lhs, r.rel.rhs]) visit(side);
  for (const q of s.requires) {
    visit(q.term);
    for (const w of q.when) for (const side of [w.lhs, w.rhs]) visit(side);
  }
  for (const shape of s.yields) for (const d of shape.dims) visit(d);
  return new Map([...found].sort(([a], [b]) => compareText(a, b)));
}

/** An opened division. */
export interface OpenDivision {
  /** The path of its first term, in path order. */
  readonly at: Path;
  /** The first term's argument, as written: for a `$ceil`, the division is of its negation. */
  readonly dividend: Term;
  /** Its divisor: `undefined` for `$floor` and `$ceil`, which divide by 1. */
  readonly divisor: Term | undefined;
  /** The path of its defining equation: its first term's first argument. */
  readonly equation: Path;
}

/** The opened divisions of a system, in path order, and the first term of the division each term of one is of. */
export interface OpenDivisions {
  /** The divisions, by the path of each one's first term. */
  readonly divisions: readonly OpenDivision[];
  /** For each term of an opened division, by its path, the path of the division's first term. */
  readonly of: ReadonlyMap<Path, Path>;
}

/**
 * The opened divisions among a system's terms ({@link systemTerms}).
 *
 * @example
 * ```ts
 * openDivisions(system, systemTerms(system)).divisions.map((d) => d.at);
 * // ["accepts.x[2]"], for `x: [h, w, [$div, h, 4]]` with `h` a variable
 * ```
 */
export function openDivisions(system: System, terms: ReadonlyMap<Path, Term>): OpenDivisions {
  const byKey = new Map<string, OpenDivision>();
  const of = new Map<Path, Path>();
  for (const [at, t] of terms) {
    if (t.kind !== "op" || !(t.op === "$div" || t.op === "$mod" || t.op === "$floor" || t.op === "$ceil")) continue;
    const [arg, d] = t.args as [Term, Term | undefined];
    const divisor = t.op === "$div" || t.op === "$mod" ? d : undefined;
    if (readsVariables(system, arg).size === 0) continue;
    if (divisor !== undefined && readsVariables(system, divisor).size > 0) continue;
    const dividendKey = t.op === "$ceil" ? `[$neg, ${printTerm(arg)}]` : printTerm(arg);
    const key = `${dividendKey} ${divisor === undefined ? "1" : printTerm(divisor)}`;
    let division = byKey.get(key);
    if (division === undefined) {
      division = { at, dividend: arg, divisor, equation: termPath(at, t.op, 0) };
      byKey.set(key, division);
    }
    of.set(at, division.at);
  }
  return { divisions: [...byKey.values()], of };
}

/**
 * An unknown of the determination (spec/format.md, The reference determination): a variable, by its name, or an
 * opened division's quotient or remainder, by its division's path.
 */
export type Unknown =
  | { readonly kind: "variable"; readonly name: string }
  | { readonly kind: "part"; readonly part: DivisionPart; readonly division: Path };

/**
 * The key an unknown goes by in sets and maps: a variable's name, or a part's {@link partKey}.
 *
 * @example
 * ```ts
 * unknownKey({ kind: "part", part: "remainder", division: "accepts.a[0]" }); // "remainder accepts.a[0]"
 * ```
 */
export function unknownKey(u: Unknown): string {
  return u.kind === "variable" ? u.name : partKey(u.part, u.division);
}

/**
 * The unknown a key names ({@link unknownKey}).
 *
 * @example
 * ```ts
 * unknownOf("h"); // { kind: "variable", name: "h" }
 * unknownOf("quotient accepts.a[0]"); // { kind: "part", part: "quotient", division: "accepts.a[0]" }
 * ```
 */
export function unknownOf(key: string): Unknown {
  const space = key.indexOf(" ");
  if (space < 0) return { kind: "variable", name: key };
  const part = key.slice(0, space) === "remainder" ? "remainder" : "quotient";
  return { kind: "part", part, division: key.slice(space + 1) };
}

/** Whether a key names a variable, not a quotient or a remainder. */
export function isVariableKey(key: string): boolean {
  return !key.includes(" ");
}

/**
 * Orders unknowns' keys as a result lists a block's unknowns: variables by name, then quotients and remainders by
 * their division's path, a quotient before the remainder of its division.
 *
 * @example
 * ```ts
 * ["remainder a", "w", "quotient a", "h"].sort(compareUnknowns); // ["h", "w", "quotient a", "remainder a"]
 * ```
 */
export function compareUnknowns(a: string, b: string): number {
  const x = unknownOf(a);
  const y = unknownOf(b);
  if (x.kind === "variable" || y.kind === "variable") {
    if (x.kind === "variable" && y.kind === "variable") return compareText(x.name, y.name);
    return x.kind === "variable" ? -1 : 1;
  }
  return compareText(x.division, y.division) || (x.part === y.part ? 0 : x.part === "quotient" ? -1 : 1);
}

/**
 * The path of a node of an opened division that is written nowhere, by its role: the negation a `$ceil`'s division
 * divides, `c·k + m` and its product, the parts the defining equation reads, and the divisor 1 of a `$floor` or a
 * `$ceil`. No written path holds `#`.
 *
 * @example
 * ```ts
 * syntheticPath("accepts.a[0]", "rest"); // "accepts.a[0]#rest"
 * ```
 */
export function syntheticPath(division: Path, role: string): Path {
  return `${division}#${role}`;
}

/**
 * The division whose unwritten node a path is ({@link syntheticPath}), or `undefined` for a written path.
 *
 * @example
 * ```ts
 * syntheticOwner("accepts.a[0]#rest"); // "accepts.a[0]"
 * syntheticOwner("accepts.a[0].$div[0]"); // undefined
 * ```
 */
export function syntheticOwner(at: Path): Path | undefined {
  const hash = at.indexOf("#");
  return hash < 0 ? undefined : at.slice(0, hash);
}

/** An opened division of an {@link OpenedSystem}, with its defining equation's sides over the opened system. */
export interface OpenedDivision {
  /** The path of its first term, in path order. */
  readonly at: Path;
  /** Its defining equation's path: its first term's first argument. */
  readonly equation: Path;
  /** Its terms as written, `$div`, `$mod`, `$floor` and `$ceil`, in path order. */
  readonly terms: readonly OpTerm[];
  /** Its quotient's key ({@link partKey}). */
  readonly quotient: string;
  /** Its remainder's key ({@link partKey}). */
  readonly remainder: string;
  /** The defining equation's left side, the dividend, opened: for a `$ceil`'s division, its argument negated. */
  readonly dividend: Term;
  /** The divisor, `c`: the first term's, or the constant 1 for a `$floor`'s or a `$ceil`'s. */
  readonly divisor: Term;
  /** The defining equation's right side, `c·k + m`: `[$add, [$mul, c, k], m]`, written nowhere. */
  readonly rest: Term;
}

/** A system with its divisions opened: what determine and the stages after it solve. */
export interface OpenedSystem extends System {
  /** The opened divisions, in path order. */
  readonly divisions: readonly OpenedDivision[];
}

/**
 * Opens a system's divisions ({@link openDivisions}): each term of an opened division, in the syms' definitions, the
 * accepted dims, the rules, the declared requirements and the yields, becomes a part, which reads its division's
 * quotient or remainder. The requirements are kept as resolve gives them. A system with no opened division is the
 * same system, with none.
 *
 * @example
 * ```ts
 * const opened = openSystem(system); // a: [[$div, h, 4], [$mod, h, 4]]
 * opened.accepts[0].dims.map((d) => d.kind); // ["part", "part"]
 * printTerm(opened.divisions[0].rest); // "[$add, [$mul, 4, {quotient: accepts.a[0]}], {remainder: accepts.a[0]}]"
 * ```
 */
export function openSystem(system: System): OpenedSystem {
  const terms = systemTerms(system);
  const { divisions, of } = openDivisions(system, terms);
  const open = (t: Term): Term => {
    switch (t.kind) {
      case "op": {
        const division = of.get(t.at);
        if (division !== undefined) {
          return { kind: "part", part: t.op === "$mod" ? "remainder" : "quotient", division, written: t, at: t.at };
        }
        return { ...t, args: t.args.map(open) };
      }
      case "if": {
        const then = open(t.then);
        return { kind: "if", cond: openRel(t.cond), then, else: open(t.else), at: t.at };
      }
      default:
        return t;
    }
  };
  const openRel = (r: Rel): Rel => ({ ...r, lhs: open(r.lhs), rhs: open(r.rhs) });
  const termsOf = new Map<Path, OpTerm[]>();
  for (const [at, division] of of) {
    const t = terms.get(at);
    if (t?.kind === "op") termsOf.set(division, [...(termsOf.get(division) ?? []), t]);
  }
  const opened: OpenedDivision[] = divisions.map((d) => {
    const syn = (role: string) => syntheticPath(d.at, role);
    const first = termsOf.get(d.at)?.[0];
    const arg = open(d.dividend);
    const dividend: Term = first?.op === "$ceil" ? { kind: "op", op: "$neg", args: [arg], at: syn("dividend") } : arg;
    const divisor: Term =
      d.divisor === undefined ? { kind: "const", value: Rat.ONE, at: syn("divisor") } : open(d.divisor);
    const leaf = (part: DivisionPart): Term => ({
      kind: "part",
      part,
      division: d.at,
      written: undefined,
      at: syn(part),
    });
    const product: Term = { kind: "op", op: "$mul", args: [divisor, leaf("quotient")], at: syn("product") };
    return {
      at: d.at,
      equation: d.equation,
      terms: termsOf.get(d.at) ?? [],
      quotient: partKey("quotient", d.at),
      remainder: partKey("remainder", d.at),
      dividend,
      divisor,
      rest: { kind: "op", op: "$add", args: [product, leaf("remainder")], at: syn("rest") },
    };
  });
  return {
    ...system,
    syms: system.syms.map((x) => ({ ...x, def: open(x.def) })),
    rules: system.rules.map((r) => ({ ...r, rel: openRel(r.rel) })),
    requires: system.requires.map((q) => ({ ...q, term: open(q.term), when: q.when.map(openRel) })),
    accepts: system.accepts.map((a) => ({ ...a, dims: a.dims.map(open) })),
    yields: system.yields.map((y) => ({ ...y, dims: y.dims.map(open) })),
    divisions: opened,
  };
}
