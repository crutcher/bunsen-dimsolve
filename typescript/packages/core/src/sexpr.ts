/**
 * The S-expression reader and printer (spec/format.md, Expressions).
 *
 * {@link parseExpr} reads an expression's text into a surface {@link Expr}, each node with its term path, or the
 * problems it has: `syntax`, `arity`, `reserved_name` and `bound`, at the paths the format gives them. Nothing
 * here knows what a name refers to: that is resolve's. {@link printExpr} writes the one printed form results compare.
 *
 * @module
 */
import { type Path, termPath } from "./path.js";
import type { Problem } from "./problems.js";
import { Rat } from "./rational.js";
import { arityOk, isNameToken, isOperator, isReserved, type Operator } from "./syntax.js";

/** A surface expression, as read, each node at its term path. */
export type Expr =
  | { readonly kind: "number"; readonly value: Rat; readonly at: Path }
  | { readonly kind: "name"; readonly name: string; readonly at: Path }
  | { readonly kind: "list"; readonly op: Operator; readonly args: readonly Expr[]; readonly at: Path };

/** The S-expression tree before its tokens are classified. */
type Tree = { readonly token: string } | { readonly items: readonly Tree[] };

function tokenize(text: string): string[] {
  return text.match(/[()]|[^\s()]+/g) ?? [];
}

/** Builds the one tree the tokens hold, or `undefined` when they hold none, or more than one. */
function tree(tokens: readonly string[]): Tree | undefined {
  let i = 0;
  const one = (): Tree | undefined => {
    const t = tokens[i++];
    if (t === undefined || t === ")") return undefined;
    if (t !== "(") return { token: t };
    const items: Tree[] = [];
    for (;;) {
      const next = tokens[i];
      if (next === undefined) return undefined;
      if (next === ")") {
        i++;
        return { items };
      }
      const item = one();
      if (item === undefined) return undefined;
      items.push(item);
    }
  };
  const t = one();
  return t !== undefined && i === tokens.length ? t : undefined;
}

function atom(token: string, at: Path, problems: Problem[]): Expr | undefined {
  const value = Rat.parse(token);
  if (value?.isBounded() === false) {
    problems.push({ at, code: "bound", message: `${value} is past the bound, ±(2⁵³ − 1)` });
    return undefined;
  }
  if (value !== undefined) return { kind: "number", value, at };
  if (!isNameToken(token)) {
    problems.push({ at, code: "syntax", message: `'${token}' is neither a number atom nor a name` });
    return undefined;
  }
  if (isReserved(token)) {
    problems.push({ at, code: "reserved_name", message: `'${token}' is a reserved word` });
    return undefined;
  }
  return { kind: "name", name: token, at };
}

function classify(t: Tree, at: Path, problems: Problem[]): Expr | undefined {
  if ("token" in t) return atom(t.token, at, problems);
  const [head, ...rest] = t.items;
  if (head === undefined || !("token" in head)) {
    // A list whose first item is a list has no term paths inside it, so nothing inside it is checked.
    problems.push({ at, code: "syntax", message: "a list's first item is not an operator or a relation" });
    return undefined;
  }
  const args = rest.map((a, i) => classify(a, termPath(at, head.token, i), problems));
  if (!isOperator(head.token)) {
    problems.push({ at, code: "syntax", message: "a list's first item is not an operator or a relation" });
    return undefined;
  }
  const op = head.token;
  if (!arityOk(op, rest.length)) {
    problems.push({ at, code: "arity", message: `'${op}' doesn't take ${rest.length} arguments` });
    return undefined;
  }
  if (args.some((a) => a === undefined)) return undefined;
  return { kind: "list", op, args: args as Expr[], at };
}

/**
 * Reads an expression's text, written at `at`: its surface expression, or its problems.
 *
 * @example
 * ```ts
 * parseExpr("($add ($mul h_win tile) 2)", "accepts.a[1]");
 * // { expr: { kind: "list", op: "+", args: [{ kind: "list", op: "*", at: "accepts.a[1].$add[0]", … }, …], … } }
 * parseExpr("(foo $x)", "x").problems; // [{ at: "x", code: "syntax", … }, { at: "x.foo[0]", code: "syntax", … }]
 * parseExpr("($neg h w)", "x").problems; // [{ at: "x", code: "arity", … }]
 * ```
 */
export function parseExpr(text: string, at: Path): { readonly expr: Expr } | { readonly problems: Problem[] } {
  const t = tree(tokenize(text));
  if (t === undefined) {
    return { problems: [{ at, code: "syntax", message: "the text is not one S-expression" }] };
  }
  const problems: Problem[] = [];
  const expr = classify(t, at, problems);
  return expr === undefined ? { problems } : { expr };
}

/**
 * Prints an expression in the one form results write: tokens separated by one space, none after `(` or before
 * `)`, each number reduced.
 *
 * @example
 * ```ts
 * const r = parseExpr("( $lt  ($mul 2 pad)  6/4 )", "x");
 * if ("expr" in r) printExpr(r.expr); // "($lt ($mul 2 pad) 3/2)"
 * ```
 */
export function printExpr(e: Expr): string {
  switch (e.kind) {
    case "number":
      return e.value.toString();
    case "name":
      return e.name;
    case "list":
      return `(${[e.op, ...e.args.map(printExpr)].join(" ")})`;
  }
}
