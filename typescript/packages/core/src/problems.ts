/**
 * The problems of an invalid case or an invalid instance (spec/format.md, Problem codes), and their order.
 *
 * Read reports the first nine codes, resolve the rest; both report `bound`, read for a number written past the
 * bound, resolve for a constant's value past it. A problem is compared by its path and its code only; its message
 * is this implementation's own.
 *
 * @module
 */
import { compareText, type Path } from "./path.js";

/** The codes read reports. */
export type ReadCode =
  | "yaml"
  | "wrong_kind"
  | "unknown_key"
  | "missing_key"
  | "syntax"
  | "not_a_number"
  | "reserved_name"
  | "text_form"
  | "arity"
  | "bound";

/** The codes resolve reports. */
export type ResolveCode =
  | "unknown_name"
  | "duplicate_name"
  | "relation_position"
  | "let_order"
  | "membership_form"
  | "given_mismatch"
  | "operand_domain"
  | "never_holds"
  | "bound";

/** Every problem code. */
export type ProblemCode = ReadCode | ResolveCode;

/** One problem of an invalid case: where, and which rule it breaks. */
export interface Problem {
  /** The path of the position at fault. */
  readonly at: Path;
  /** The rule it breaks. */
  readonly code: ProblemCode;
  /** A message for a reader: this implementation's own, never compared. */
  readonly message: string;
}

/**
 * A problem as a stage file or a result writes it: its path and its code, no message. A {@link Problem} is one; so
 * is a problem loaded from a stage file, which has no message.
 */
export interface StageProblem {
  /** The path of the position at fault. */
  readonly at: Path;
  /** The rule it breaks. */
  readonly code: string;
}

/**
 * The problems in the result's order: by `at`, by code point, then by `code`, each reported once.
 *
 * @example
 * ```ts
 * sortProblems([
 *   { at: "x[2]", code: "syntax", message: "" },
 *   { at: "x[10]", code: "arity", message: "" },
 *   { at: "x[2]", code: "syntax", message: "again" },
 * ]).map((p) => p.at); // ["x[10]", "x[2]"]
 * ```
 */
export function sortProblems(problems: readonly Problem[]): Problem[] {
  const sorted = [...problems].sort((a, b) => compareText(a.at, b.at) || compareText(a.code, b.code));
  return sorted.filter((p, i) => i === 0 || p.at !== sorted[i - 1]?.at || p.code !== sorted[i - 1]?.code);
}
