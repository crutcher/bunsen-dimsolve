/**
 * Paths into a case (spec/format.md, Paths), and the one order in which results list them.
 *
 * A document path joins keys with `.` and list items as `[i]`; a term path adds `/i` for each step into an
 * S-expression. Every list a result gives (problems, requirements, failures) is ordered by its paths compared as
 * text, by code point, which {@link compareText} gives.
 *
 * @module
 */

/** A path into a case: a document path, a term path, `$values.<name>`, or `(root)`. */
export type Path = string;

/** The path of the whole document. */
export const ROOT: Path = "(root)";

/**
 * The path of a key in the map at `parent`; at the top level (`parent` is `""`), the key alone.
 *
 * @example
 * ```ts
 * keyPath("contract", "accepts"); // "contract.accepts"
 * keyPath("", "contract"); // "contract"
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
 * itemPath("contract.accepts.a", 1); // "contract.accepts.a[1]"
 * ```
 */
export function itemPath(parent: Path, i: number): Path {
  return `${parent}[${i}]`;
}

/**
 * The term path of argument `i` of the S-expression list at `parent`, the operator not counted.
 *
 * @example
 * ```ts
 * termPath("contract.accepts.a[1]", 0); // "contract.accepts.a[1]/0"
 * ```
 */
export function termPath(parent: Path, i: number): Path {
  return `${parent}/${i}`;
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
