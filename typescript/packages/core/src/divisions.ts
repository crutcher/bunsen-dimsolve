/**
 * The system's compound terms, and its opened divisions (spec/levels.md, L3), which resolve gives at every level.
 *
 * A **division** divides a dividend by a divisor: `(div e c)` and `(mod e c)` divide `e` by `c`, `(floor e)` divides
 * `e` by 1, and `(ceil e)` divides `(neg e)` by 1. Terms whose dividends print the same, and whose divisors do too,
 * are of one division, at its **first term**, the first in path order. A division is **opened** when its dividend
 * reads a variable and its divisor reads none. Its **defining equation**, `e = c·k + m`, is at the path of its first
 * term's first argument (`/0`). Opening changes no value: a division's quotient and remainder are bound with its
 * dividend at every level, so below L3 each defining equation holds, and defines nothing.
 *
 * @module
 */
import { compareText, type Path, termPath } from "./path.js";
import { printTerm, readsVariables, type System, type Term } from "./system.js";

/**
 * Every compound term of a system, an operator applied, by path, in path order: those of the syms' definitions,
 * the accepted dims, the written rules' sides, the declared requirements' terms and their guards' sides, and the
 * yielded dims, an `if`'s relation's sides among them.
 *
 * @example
 * ```ts
 * [...systemTerms(system).keys()]; // ["contract.accepts.x[2]", "contract.let.twice_n", …]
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
  /** The first term's argument, as written: for a `ceil`, the division is of its negation. */
  readonly dividend: Term;
  /** Its divisor: `undefined` for `floor` and `ceil`, which divide by 1. */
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
 * // ["contract.accepts.x[2]"], for `x: [h, w, (div h 4)]` with `h` a variable
 * ```
 */
export function openDivisions(system: System, terms: ReadonlyMap<Path, Term>): OpenDivisions {
  const byKey = new Map<string, OpenDivision>();
  const of = new Map<Path, Path>();
  for (const [at, t] of terms) {
    if (t.kind !== "op" || !(t.op === "div" || t.op === "mod" || t.op === "floor" || t.op === "ceil")) continue;
    const [arg, d] = t.args as [Term, Term | undefined];
    const divisor = t.op === "div" || t.op === "mod" ? d : undefined;
    if (readsVariables(system, arg).size === 0) continue;
    if (divisor !== undefined && readsVariables(system, divisor).size > 0) continue;
    const dividendKey = t.op === "ceil" ? `(neg ${printTerm(arg)})` : printTerm(arg);
    const key = `${dividendKey} ${divisor === undefined ? "1" : printTerm(divisor)}`;
    let division = byKey.get(key);
    if (division === undefined) {
      division = { at, dividend: arg, divisor, equation: termPath(at, 0) };
      byKey.set(key, division);
    }
    of.set(at, division.at);
  }
  return { divisions: [...byKey.values()], of };
}
