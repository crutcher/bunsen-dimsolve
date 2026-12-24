/**
 * Expressions as YAML (spec/format.md, Expressions): reading one from the YAML node a case holds, and writing one
 * back as data.
 *
 * An atom is a YAML scalar, a number or a name, and a term is a YAML list whose first item is its operator or its
 * relation and whose other items are expressions. {@link readExpr} reads a node into a surface {@link Expr}, each
 * node with its term path, or reports the problems it has: `syntax`, `arity`, `reserved_name`, `bound` and
 * `wrong_kind`, at the paths the format gives them. Nothing here knows what a name refers to: that is resolve's.
 * {@link exprData} writes an expression as the tree writes it, each term a list ([Writing an
 * expression](spec/format.md)).
 *
 * @module
 */
import { type Path, termPath } from "./path.js";
import type { Problem } from "./problems.js";
import { Rat } from "./rational.js";
import type { ResultData } from "./result.js";
import { arityOk, isNameToken, isOperator, isReserved, type Operator } from "./syntax.js";
import type { YNode } from "./yaml.js";

/** A surface expression, as read, each node at its term path. */
export type Expr =
  | { readonly kind: "number"; readonly value: Rat; readonly at: Path }
  | { readonly kind: "name"; readonly name: string; readonly at: Path }
  | { readonly kind: "list"; readonly op: Operator; readonly args: readonly Expr[]; readonly at: Path };

/** An atom written as a YAML string: a number atom or a name. */
function atom(text: string, at: Path, problems: Problem[]): Expr | undefined {
  const value = Rat.parse(text);
  if (value?.isBounded() === false) {
    problems.push({ at, code: "bound", message: `${value} is past the bound, ±(2⁵³ − 1)` });
    return undefined;
  }
  if (value !== undefined) return { kind: "number", value, at };
  if (!isNameToken(text)) {
    problems.push({ at, code: "syntax", message: `'${text}' is neither a number atom nor a name` });
    return undefined;
  }
  if (isReserved(text)) {
    problems.push({ at, code: "reserved_name", message: `'${text}' is a reserved word` });
    return undefined;
  }
  return { kind: "name", name: text, at };
}

/** A term: a list headed by an operator or a relation, each argument read at its term path. */
function term(items: readonly YNode[], at: Path, problems: Problem[]): Expr | undefined {
  const [head, ...rest] = items;
  if (head?.kind !== "str" || !isOperator(head.value)) {
    // Nothing inside a list headed by no operator is checked: it has no term paths.
    problems.push({ at, code: "syntax", message: "a list's first item is not an operator or a relation" });
    return undefined;
  }
  const op = head.value;
  const args = rest.map((a, i) => readExpr(a, termPath(at, op, i), problems));
  if (!arityOk(op, rest.length)) {
    problems.push({ at, code: "arity", message: `'${op}' doesn't take ${rest.length} arguments` });
    return undefined;
  }
  if (args.some((a) => a === undefined)) return undefined;
  return { kind: "list", op, args: args as Expr[], at };
}

/**
 * Reads the expression a YAML node holds, written at `at`: its surface expression, or `undefined` with its
 * problems pushed onto `problems`. Every term of an expression is checked, each argument an expression position of
 * its own.
 *
 * @example
 * ```ts
 * const problems: Problem[] = [];
 * readExpr(readYaml("[$add, [$mul, h_win, tile], 2]") as YNode, "accepts.a[1]", problems);
 * // { kind: "list", op: "$add", args: [{ kind: "list", op: "$mul", at: "accepts.a[1].$add[0]", … }, …], … }
 * readExpr(readYaml("[$neg, a, off]") as YNode, "x", problems); // undefined
 * problems; // [{ at: "x", code: "arity", … }, { at: "x.$neg[1]", code: "reserved_name", … }]
 * ```
 */
export function readExpr(node: YNode, at: Path, problems: Problem[]): Expr | undefined {
  switch (node.kind) {
    case "int":
      return { kind: "number", value: Rat.of(node.value), at };
    case "str":
      return atom(node.value, at, problems);
    case "seq":
      return term(node.items, at, problems);
    case "bool":
    case "null":
      problems.push({ at, code: "reserved_name", message: `a YAML ${node.kind} is not an expression` });
      return undefined;
    case "float":
      problems.push({ at, code: "syntax", message: `'${node.text}' is not a number atom: no decimal fractions` });
      return undefined;
    case "map":
      problems.push({ at, code: "wrong_kind", message: "an expression is a YAML scalar or a list, not a map" });
      return undefined;
  }
}

/**
 * An expression as the tree writes it: a number as a number, a name as a string, a term as a list headed by its
 * operator. {@link writeYaml} writes each term in flow style, as `[$lt, [$mul, 2, pad], "3/2"]`.
 *
 * @example
 * ```ts
 * const e = readExpr(readYaml("[$lt, [$mul, 2, pad], 6/4]") as YNode, "x", []);
 * if (e !== undefined) exprData(e); // ["$lt", ["$mul", 2, "pad"], 3/2], the numbers as Rats
 * ```
 */
export function exprData(e: Expr): ResultData {
  switch (e.kind) {
    case "number":
      return e.value;
    case "name":
      return e.name;
    case "list":
      return [e.op, ...e.args.map(exprData)];
  }
}
