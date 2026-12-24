/**
 * The expression language's words (spec/format.md, Operators and Relations): each operator's arity and the level
 * that introduces it, and the reserved names.
 *
 * @module
 */
import type { Level } from "./profile.js";

/** The value operators, each `$` and a word. */
export const VALUE_OPERATORS = [
  "$add",
  "$mul",
  "$sub",
  "$neg",
  "$ratio",
  "$div",
  "$mod",
  "$floor",
  "$ceil",
  "$min",
  "$max",
  "$abs",
  "$if",
  "$pow",
] as const;

/** A value operator: the first item of a list that gives a value. */
export type ValueOperator = (typeof VALUE_OPERATORS)[number];

/** The relations, each `$` and a word. */
export const RELATIONS = ["$eq", "$lt", "$le", "$gt", "$ge", "$ne"] as const;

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
  $add: { min: 2, max: MANY, level: "L0" },
  $mul: { min: 2, max: MANY, level: "L0" },
  $sub: { min: 2, max: 2, level: "L0" },
  $neg: { min: 1, max: 1, level: "L0" },
  $ratio: { min: 2, max: 2, level: "L0" },
  $div: { min: 2, max: 2, level: "L3" },
  $mod: { min: 2, max: 2, level: "L3" },
  $floor: { min: 1, max: 1, level: "L3" },
  $ceil: { min: 1, max: 1, level: "L3" },
  $min: { min: 2, max: MANY, level: "L4" },
  $max: { min: 2, max: MANY, level: "L4" },
  $abs: { min: 1, max: 1, level: "L4" },
  $if: { min: 1, max: 3, level: "L4" },
  $pow: { min: 2, max: 2, level: "L5" },
  $eq: { min: 2, max: 2, level: "L0" },
  $lt: { min: 2, max: 2, level: "L4" },
  $le: { min: 2, max: 2, level: "L4" },
  $gt: { min: 2, max: 2, level: "L4" },
  $ge: { min: 2, max: 2, level: "L4" },
  $ne: { min: 2, max: 2, level: "L4" },
};

/**
 * Whether a token is an operator or a relation. Each is `$` and a word, and no name holds `$`, so an operator never
 * shares a spelling with a name: `$max` is an operator, and `max` a name.
 *
 * @example
 * ```ts
 * isOperator("$max"); // true
 * isOperator("max"); // false
 * isOperator("$x"); // false
 * ```
 */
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
 * arityOk("$neg", 2); // false
 * arityOk("$if", 1); // true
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
 * operatorLevel("$abs"); // "L4"
 * ```
 */
export function operatorLevel(op: Operator): Level {
  return INFO[op].level;
}

/**
 * The relation that holds exactly where `r` doesn't: `$eq` and `$ne`, `$lt` and `$ge`, `$gt` and `$le` swap
 * (spec/stages.md, resolve).
 */
export function negateRelation(r: Relation): Relation {
  switch (r) {
    case "$eq":
      return "$ne";
    case "$ne":
      return "$eq";
    case "$lt":
      return "$ge";
    case "$ge":
      return "$lt";
    case "$gt":
      return "$le";
    case "$le":
      return "$gt";
  }
}

/** The `name` grammar, lowercase snake_case: `[a-z] [a-z0-9]* ('_' [a-z0-9]+)*`. */
const NAME = /^[a-z][a-z0-9]*(_[a-z0-9]+)*$/;

/** Whether a text matches the `name` grammar, reserved or not. */
export function isNameToken(text: string): boolean {
  return NAME.test(text);
}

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
 * Whether a name is reserved (spec/format.md, Reserved names): a Python keyword, hard or soft, or a word some YAML
 * reader takes for something other than a string. `y` and `n` are left free, and so are the operators' words:
 * `max` is a name, since the operator is `$max`.
 *
 * @example
 * ```ts
 * isReserved("off"); // true
 * isReserved("class"); // true
 * isReserved("if"); // true: a Python keyword
 * isReserved("n"); // false
 * isReserved("max"); // false
 * ```
 */
export function isReserved(name: string): boolean {
  return PYTHON_KEYWORDS.has(name) || YAML_WORDS.has(name);
}
