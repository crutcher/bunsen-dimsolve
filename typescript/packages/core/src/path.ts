/**
 * Paths into a case (spec/format.md, Paths), and the one order in which results list them.
 *
 * Paths are contract-relative. A contract path starts at one of the contract's sections, with no root, joins keys
 * with `.` and list items as `[i]`: `accepts.a[1]`. A term path adds a step `.op[i]` for each list it steps into,
 * with `op` the list's operator or relation and `i` the argument's index, the operator not counted:
 * `accepts.a[1].$add[0].$mul[1]`. A path outside the contract starts with `$`: a caller's values, `$values.<name>` and
 * `$accept.<shape>[i]`, and the case document, `$case` and `$case.<keys>`. Every list a result gives (problems,
 * requirements, failures) is ordered by its paths compared as text, by code point, which {@link compareText} gives.
 *
 * @module
 */

/**
 * A path into a case: a contract path, a term path, a caller's value (`$values.<name>`, `$accept.<shape>[i]`), or a
 * path into the case outside the contract (`$case`, `$case.<keys>`).
 */
export type Path = string;

/** The path of the case document as a whole. */
export const CASE: Path = "$case";

/** The path of a caller's parameter values as a whole, as where one is missing. */
export const VALUES: Path = "$values";

/** The path of the contract as a whole, as where it is not a map. A path into it starts at a section instead. */
export const CONTRACT: Path = "$case.contract";

/**
 * The path of a key in the map at `parent`; in the contract (`parent` is `""`), the key alone.
 *
 * @example
 * ```ts
 * keyPath("", "accepts"); // "accepts"
 * keyPath("for_some", "h"); // "for_some.h"
 * keyPath(CASE, "instances"); // "$case.instances"
 * ```
 */
export function keyPath(parent: Path, key: string): Path {
  return parent === "" ? key : `${parent}.${key}`;
}

/**
 * The path of item `i` of the list at `parent`.
 *
 * @example
 * ```ts
 * itemPath("accepts.a", 1); // "accepts.a[1]"
 * ```
 */
export function itemPath(parent: Path, i: number): Path {
  return `${parent}[${i}]`;
}

/**
 * The term path of argument `i` of the term at `parent`, whose operator or relation is `op`: the step `.op[i]`, the
 * operator not counted, so that `i` is the YAML item's index less one.
 *
 * @example
 * ```ts
 * termPath("accepts.a[1]", "$add", 0); // "accepts.a[1].$add[0]"
 * termPath(termPath("accepts.a[1]", "$add", 0), "$mul", 1); // "accepts.a[1].$add[0].$mul[1]"
 * ```
 */
export function termPath(parent: Path, op: string, i: number): Path {
  return `${parent}.${op}[${i}]`;
}

/**
 * The path of the value given for dim `i` of the accepted shape `shape`.
 *
 * @example
 * ```ts
 * acceptPath("x", 0); // "$accept.x[0]"
 * ```
 */
export function acceptPath(shape: string, i: number): Path {
  return `$accept.${shape}[${i}]`;
}

/**
 * The path of a parameter's value, in the instance whose result reports it.
 *
 * @example
 * ```ts
 * valuesPath("tile"); // "$values.tile"
 * ```
 */
export function valuesPath(name: string): Path {
  return `$values.${name}`;
}

/**
 * Compares two texts by code point, as results order paths and names: negative, zero or positive. Unlike `<` on
 * JavaScript strings, which compares UTF-16 code units, this puts a character beyond U+FFFF after every one below.
 *
 * @example
 * ```ts
 * ["x[2]", "x[10]", "a"].sort(compareText); // ["a", "x[10]", "x[2]"]
 * ```
 */
export function compareText(a: string, b: string): number {
  const ia = a[Symbol.iterator]();
  const ib = b[Symbol.iterator]();
  for (;;) {
    const x = ia.next();
    const y = ib.next();
    if (x.done || y.done) return (x.done ? 0 : 1) - (y.done ? 0 : 1);
    const cx = x.value.codePointAt(0) ?? 0;
    const cy = y.value.codePointAt(0) ?? 0;
    if (cx !== cy) return cx - cy;
  }
}
