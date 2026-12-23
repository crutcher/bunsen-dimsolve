/**
 * The expression language's words (spec/format.md, Operators and Relations): each operator's arity and the level
 * that introduces it, and the reserved names.
 *
 * @module
 */
import type { Level } from "./profile.js";

/** The value operators. */
export const VALUE_OPERATORS = [
  "+",
  "*",
  "-",
  "neg",
  "/",
  "div",
  "mod",
  "floor",
  "ceil",
  "min",
  "max",
  "abs",
  "if",
  "^",
] as const;

/** A value operator: the first item of a list that gives a value. */
export type ValueOperator = (typeof VALUE_OPERATORS)[number];

/** The relations. */
export const RELATIONS = ["=", "<", "<=", ">", ">=", "!="] as const;

/** A relation: the first item of a list that compares two values. */
export type Relation = (typeof RELATIONS)[number];

/** Any word that may be the first item of a list. */
export type Operator = ValueOperator | Relation;

interface OperatorInfo {
  readonly min: number;
  readonly max: number;
  readonly level: Level;
}

const MANY = Number.POSITIVE_INFINITY;

const INFO: Readonly<Record<Operator, OperatorInfo>> = {
  "+": { min: 2, max: MANY, level: "L0" },
  "*": { min: 2, max: MANY, level: "L0" },
  "-": { min: 2, max: 2, level: "L0" },
  neg: { min: 1, max: 1, level: "L0" },
  "/": { min: 2, max: 2, level: "L0" },
  div: { min: 2, max: 2, level: "L3" },
  mod: { min: 2, max: 2, level: "L3" },
  floor: { min: 1, max: 1, level: "L3" },
  ceil: { min: 1, max: 1, level: "L3" },
  min: { min: 2, max: MANY, level: "L4" },
  max: { min: 2, max: MANY, level: "L4" },
  abs: { min: 1, max: 1, level: "L4" },
  if: { min: 1, max: 3, level: "L4" },
  "^": { min: 2, max: 2, level: "L5" },
  "=": { min: 2, max: 2, level: "L0" },
  "<": { min: 2, max: 2, level: "L4" },
  "<=": { min: 2, max: 2, level: "L4" },
  ">": { min: 2, max: 2, level: "L4" },
  ">=": { min: 2, max: 2, level: "L4" },
  "!=": { min: 2, max: 2, level: "L4" },
};

/** Whether a token is an operator or a relation. */
export function isOperator(token: string): token is Operator {
  return Object.hasOwn(INFO, token);
}

/** Whether an operator is a relation. */
export function isRelation(op: Operator): op is Relation {
  return (RELATIONS as readonly string[]).includes(op);
}

/**
 * Whether `n` arguments is an arity the operator takes.
 *
 * @example
 * ```ts
 * arityOk("neg", 2); // false
 * arityOk("if", 1); // true
 * ```
 */
export function arityOk(op: Operator, n: number): boolean {
  const info = INFO[op];
  return n >= info.min && n <= info.max;
}

/**
 * The level that introduces an operator or a relation: the level from which the determination may invert, open or
 * split a term that applies it (spec/levels.md, What a level cuts). Every level reads and evaluates it forward.
 *
 * @example
 * ```ts
 * operatorLevel("abs"); // "L4"
 * ```
 */
export function operatorLevel(op: Operator): Level {
  return INFO[op].level;
}

/**
 * The relation that holds exactly where `r` doesn't: `=` and `!=`, `<` and `>=`, `>` and `<=` swap
 * (spec/stages.md, resolve).
 */
export function negateRelation(r: Relation): Relation {
  switch (r) {
    case "=":
      return "!=";
    case "!=":
      return "=";
    case "<":
      return ">=";
    case ">=":
      return "<";
    case ">":
      return "<=";
    case "<=":
      return ">";
  }
}

/** The `name` grammar, lowercase snake_case: `[a-z] [a-z0-9]* ('_' [a-z0-9]+)*`. */
const NAME = /^[a-z][a-z0-9]*(_[a-z0-9]+)*$/;

/** Whether a text matches the `name` grammar, reserved or not. */
export function isNameToken(text: string): boolean {
  return NAME.test(text);
}

const OPERATOR_WORDS = new Set(["neg", "div", "mod", "floor", "ceil", "min", "max", "abs", "if"]);
const PYTHON_KEYWORDS = new Set([
  "and",
  "as",
  "assert",
  "async",
  "await",
  "break",
  "case",
  "class",
  "continue",
  "def",
  "del",
  "elif",
  "else",
  "except",
  "finally",
  "for",
  "from",
  "global",
  "if",
  "import",
  "in",
  "is",
  "lambda",
  "match",
  "nonlocal",
  "not",
  "or",
  "pass",
  "raise",
  "return",
  "try",
  "type",
  "while",
  "with",
  "yield",
]);
const YAML_WORDS = new Set(["true", "false", "null", "yes", "no", "on", "off"]);

/**
 * Whether a name is reserved (spec/format.md, Reserved names): an operator word, a Python keyword, hard or soft, or
 * a word some YAML reader takes for something other than a string. `y` and `n` are left free.
 *
 * @example
 * ```ts
 * isReserved("off"); // true
 * isReserved("class"); // true
 * isReserved("n"); // false
 * ```
 */
export function isReserved(name: string): boolean {
  return OPERATOR_WORDS.has(name) || PYTHON_KEYWORDS.has(name) || YAML_WORDS.has(name);
}
