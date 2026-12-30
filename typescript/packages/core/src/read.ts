/**
 * Stage 1, read (spec/stages.md): a case's text to the tree of the document, or read's problems.
 *
 * Read checks every position of spec/format.md's Reading a case: keys, kinds, number atoms, names, a contract's
 * `label` and `description` by the text rules (text.ts), and every term of each expression (expr.ts). It looks no
 * further into a position that has a problem, and nothing here knows what a name refers to. The tree it gives, a
 * {@link CaseTree}, keeps each entry's path, so that every later stage reports at a path into the case.
 *
 * An instance's values are its caller's, so a problem inside them is the instance's, not the case's (spec/format.md,
 * `instances`): the tree keeps such an instance as an {@link InstanceTree} that holds its YAML value as written and
 * its problems, and the case stays valid. A problem with an instance's name is the case's.
 *
 * @module
 */

import { type Expr, readExpr } from "./expr.js";
import { CASE, CONTRACT, itemPath, keyPath, type Path } from "./path.js";
import { type Problem, sortProblems } from "./problems.js";
import { Rat } from "./rational.js";
import { isNameToken, isReserved } from "./syntax.js";
import { Description, Label, type TextFault } from "./text.js";
import { isYamlFailure, readYaml, type YamlFailure, type YNode } from "./yaml.js";

/** A value with the path it was written at. */
export interface At<T> {
  /** The value. */
  readonly value: T;
  /** Its path. */
  readonly at: Path;
}

/** An entry of a map keyed by names: the name, at the key's path, and its value. */
export interface Entry<T> {
  /** The key. */
  readonly name: string;
  /** The key's path, which is the entry's path. */
  readonly at: Path;
  /** The value. */
  readonly value: T;
}

/** A membership as written: each key with its path. Its rules are resolve's. */
export interface MembershipTree {
  /** The membership's own path. */
  readonly at: Path;
  /** The `domain` word, unchecked. */
  readonly domain: At<string>;
  /** `ge`, if written. */
  readonly ge?: At<Rat>;
  /** `gt`, if written. */
  readonly gt?: At<Rat>;
  /** `le`, if written. */
  readonly le?: At<Rat>;
  /** `lt`, if written. */
  readonly lt?: At<Rat>;
  /**
   * `ne`, if written: a number, or a list of numbers, as written. Resolve checks that a list holds at least two, in
   * increasing order.
   */
  readonly ne?: At<Rat | readonly Rat[]>;
  /** `mod`, if written. */
  readonly mod?: At<Rat>;
  /** `rem`, if written. */
  readonly rem?: At<Rat>;
  /** The `witness` word, if written, unchecked: resolve checks that it is `public` or `internal`. */
  readonly witness?: At<string>;
}

/** A `let` entry: its expression, and its membership when written as a map with `be`. */
export interface LetTree {
  /** The definition. */
  readonly be: Expr;
  /** The declared membership, if any. */
  readonly membership?: MembershipTree;
}

/** A declared requirement (`requires`). */
export interface RequiresTree {
  /** The term that must be in the membership. */
  readonly term: Expr;
  /** The guards, in order. */
  readonly when: readonly Expr[];
  /** The membership. */
  readonly membership: MembershipTree;
}

/** A contract, as written. */
export interface ContractTree {
  /** `name`, if written: a name in no namespace, which no expression refers to. */
  readonly name?: At<string>;
  /** `label`, if written. */
  readonly label?: At<Label>;
  /** `description`, if written. */
  readonly description?: At<Description>;
  /** `params`, or `undefined` when the key is absent. */
  readonly params: readonly Entry<MembershipTree>[] | undefined;
  /** `for_some`. */
  readonly forSome: readonly Entry<MembershipTree>[];
  /** `let`, in the order written. */
  readonly let: readonly Entry<LetTree>[];
  /** `rules`. */
  readonly rules: readonly Entry<Expr>[];
  /** `requires`. */
  readonly requires: readonly Entry<RequiresTree>[];
  /** `accepts`: each shape's dims. */
  readonly accepts: readonly Entry<readonly Expr[]>[];
  /** `yields`: each shape's dims. */
  readonly yields: readonly Entry<readonly Expr[]>[];
}

/** An invocation, as written. */
export interface InvocationTree {
  /** The invocation's own path. */
  readonly at: Path;
  /** `instance`, if written. */
  readonly instance?: At<string>;
  /** The given shapes, each a list of numbers. */
  readonly shapes: readonly Entry<readonly At<Rat>[]>[];
}

/**
 * An instance, as written: its parameter values, or, when they have problems, its YAML value as written, which the
 * tree file writes back (tree.ts), and its problems, ordered by path then code.
 */
export type InstanceTree =
  | { readonly ok: true; readonly values: readonly Entry<At<Rat>>[] }
  | { readonly ok: false; readonly written: YNode; readonly problems: readonly Problem[] };

/** A case, as written: the tree of the document. */
export interface CaseTree {
  /** The contract. */
  readonly contract: ContractTree;
  /** `instances`, or `undefined` when the key is absent: each instance, as written. */
  readonly instances: readonly Entry<InstanceTree>[] | undefined;
  /** `invocations`. */
  readonly invocations: readonly Entry<InvocationTree>[];
}

/** What read gives: the tree, or the problems of an invalid case, in the result's order. */
export type ReadOutcome =
  | { readonly ok: true; readonly tree: CaseTree }
  | { readonly ok: false; readonly problems: Problem[] };

const MEMBERSHIP_KEYS = ["domain", "ge", "gt", "le", "lt", "ne", "mod", "rem", "witness"] as const;

/** Marks a position that has a problem: read looks no further into it. */
const BAD = Symbol("bad");
type Read<T> = T | typeof BAD;

class Reader {
  readonly problems: Problem[] = [];

  problem(at: Path, code: Problem["code"], message: string): typeof BAD {
    this.problems.push({ at: at === "" ? CONTRACT : at, code, message });
    return BAD;
  }

  /** A map with fixed keys: each value by key, or BAD. Unknown keys and absent required keys are problems. */
  fixedMap(node: YNode, at: Path, keys: readonly string[], required: readonly string[]): Read<Map<string, YNode>> {
    if (node.kind !== "map") return this.problem(at, "wrong_kind", `a map is needed here, not a ${node.kind}`);
    const out = new Map<string, YNode>();
    for (const e of node.entries) {
      if (e.key.kind !== "str" || !keys.includes(e.text)) {
        this.problem(keyPath(at, e.text), "unknown_key", `'${e.text}' is not a key here`);
      } else {
        out.set(e.text, e.value);
      }
    }
    for (const k of required) {
      if (!out.has(k) && !node.entries.some((e) => e.text === k)) {
        this.problem(keyPath(at, k), "missing_key", `'${k}' is required`);
      }
    }
    return out;
  }

  /** A name position: a YAML string that is a name. */
  name(node: YNode, text: string, at: Path): Read<string> {
    if (node.kind === "bool" || node.kind === "null") return this.problem(at, "reserved_name", `'${text}' is reserved`);
    if (node.kind !== "str" || !isNameToken(node.value)) return this.problem(at, "syntax", `'${text}' is not a name`);
    if (isReserved(node.value)) return this.problem(at, "reserved_name", `'${text}' is reserved`);
    return node.value;
  }

  /** A map keyed by names, each value read by `value`. */
  namedMap<T>(node: YNode, at: Path, value: (n: YNode, at: Path) => Read<T>): Read<Entry<T>[]> {
    if (node.kind !== "map") return this.problem(at, "wrong_kind", `a map is needed here, not a ${node.kind}`);
    let bad = false;
    const out: Entry<T>[] = [];
    for (const e of node.entries) {
      const entryAt = keyPath(at, e.text);
      const name = this.name(e.key, e.text, entryAt);
      const v = value(e.value, entryAt);
      if (name === BAD || v === BAD) bad = true;
      else out.push({ name, at: entryAt, value: v });
    }
    return bad ? BAD : out;
  }

  list<T>(node: YNode, at: Path, item: (n: YNode, at: Path) => Read<T>): Read<T[]> {
    if (node.kind !== "seq") return this.problem(at, "wrong_kind", `a list is needed here, not a ${node.kind}`);
    const out = node.items.map((n, i) => item(n, itemPath(at, i)));
    return out.some((x) => x === BAD) ? BAD : (out as T[]);
  }

  number(node: YNode, at: Path): Read<At<Rat>> {
    if (node.kind === "int") return { value: Rat.of(node.value), at };
    if (node.kind === "str") {
      const value = Rat.parse(node.value);
      if (value?.isBounded() === false) return this.problem(at, "bound", `${value} is past the bound, ±(2⁵³ − 1)`);
      if (value !== undefined) return { value, at };
    }
    return this.problem(at, "not_a_number", "a number is needed here: a YAML integer, or a number atom");
  }

  expr(node: YNode, at: Path): Read<Expr> {
    return readExpr(node, at, this.problems) ?? BAD;
  }

  /** A text position: a YAML string, by the text rules that `parse` keeps. */
  text<T extends Label | Description>(node: YNode, at: Path, parse: (text: string) => T | TextFault): Read<At<T>> {
    if (node.kind !== "str") return this.problem(at, "wrong_kind", `a string is needed here, not a ${node.kind}`);
    const t = parse(node.value);
    if ("fault" in t) return this.problem(at, "text_form", t.fault);
    return { value: t, at };
  }

  word(node: YNode, at: Path): Read<At<string>> {
    if (node.kind !== "str") return this.problem(at, "wrong_kind", "a word is needed here");
    return { value: node.value, at };
  }

  /** The membership keys of a map already read as a fixed map. */
  membershipOf(m: Map<string, YNode>, at: Path): Read<MembershipTree> {
    let bad = false;
    const num = (k: string): At<Rat> | undefined => {
      const n = m.get(k);
      if (n === undefined) return undefined;
      const r = this.number(n, keyPath(at, k));
      if (r === BAD) bad = true;
      return r === BAD ? undefined : r;
    };
    const excluded = (): At<Rat | readonly Rat[]> | undefined => {
      const n = m.get("ne");
      if (n === undefined || n.kind !== "seq") return num("ne");
      const neAt = keyPath(at, "ne");
      const items = this.list(n, neAt, (x, p) => this.number(x, p));
      if (items === BAD) bad = true;
      return items === BAD ? undefined : { value: items.map((i) => i.value), at: neAt };
    };
    const d = m.get("domain");
    const domain = d === undefined ? BAD : this.word(d, keyPath(at, "domain"));
    const w = m.get("witness");
    const witness = w === undefined ? undefined : this.word(w, keyPath(at, "witness"));
    const fields = {
      ge: num("ge"),
      gt: num("gt"),
      le: num("le"),
      lt: num("lt"),
      mod: num("mod"),
      rem: num("rem"),
    };
    const ne = excluded();
    if (bad || domain === BAD || witness === BAD) return BAD;
    const out: { -readonly [K in keyof MembershipTree]: MembershipTree[K] } = { at, domain };
    for (const [k, v] of Object.entries(fields) as [keyof typeof fields, At<Rat> | undefined][]) {
      if (v !== undefined) out[k] = v;
    }
    if (ne !== undefined) out.ne = ne;
    if (witness !== undefined) out.witness = witness;
    return out;
  }

  membership(node: YNode, at: Path): Read<MembershipTree> {
    const m = this.fixedMap(node, at, MEMBERSHIP_KEYS, ["domain"]);
    return m === BAD ? BAD : this.membershipOf(m, at);
  }

  letEntry(node: YNode, at: Path): Read<LetTree> {
    if (node.kind !== "map") {
      const be = this.expr(node, at);
      return be === BAD ? BAD : { be };
    }
    const m = this.fixedMap(node, at, ["be", ...MEMBERSHIP_KEYS], ["be", "domain"]);
    if (m === BAD) return BAD;
    const b = m.get("be");
    const be = b === undefined ? BAD : this.expr(b, keyPath(at, "be"));
    const membership = this.membershipOf(m, at);
    return be === BAD || membership === BAD ? BAD : { be, membership };
  }

  requiresEntry(node: YNode, at: Path): Read<RequiresTree> {
    const m = this.fixedMap(node, at, ["term", "when", ...MEMBERSHIP_KEYS], ["term", "domain"]);
    if (m === BAD) return BAD;
    const t = m.get("term");
    const term = t === undefined ? BAD : this.expr(t, keyPath(at, "term"));
    const w = m.get("when");
    const when = w === undefined ? [] : this.list(w, keyPath(at, "when"), (n, p) => this.expr(n, p));
    const membership = this.membershipOf(m, at);
    return term === BAD || when === BAD || membership === BAD ? BAD : { term, when, membership };
  }

  contract(node: YNode, at: Path): Read<ContractTree> {
    const keys = [
      "name",
      "label",
      "description",
      "params",
      "for_some",
      "let",
      "rules",
      "requires",
      "accepts",
      "yields",
    ];
    const m = this.fixedMap(node, at, keys, ["for_some"]);
    if (m === BAD) return BAD;
    const n = m.get("name");
    const nameAt = keyPath(at, "name");
    const name = n === undefined ? undefined : this.name(n, n.kind === "str" ? n.value : "", nameAt);
    const l = m.get("label");
    const label = l === undefined ? undefined : this.text(l, keyPath(at, "label"), (t) => Label.parse(t));
    const d = m.get("description");
    const description =
      d === undefined ? undefined : this.text(d, keyPath(at, "description"), (t) => Description.parse(t));
    const opt = <T>(k: string, f: (n: YNode, p: Path) => Read<T[]>): Read<T[] | undefined> => {
      const n = m.get(k);
      return n === undefined ? undefined : f(n, keyPath(at, k));
    };
    const dims = (n: YNode, p: Path) => this.list(n, p, (x, q) => this.expr(x, q));
    const params = opt("params", (n, p) => this.namedMap(n, p, (x, q) => this.membership(x, q)));
    const forSome = opt("for_some", (n, p) => this.namedMap(n, p, (x, q) => this.membership(x, q)));
    const lets = opt("let", (n, p) => this.namedMap(n, p, (x, q) => this.letEntry(x, q)));
    const rules = opt("rules", (n, p) => this.namedMap(n, p, (x, q) => this.expr(x, q)));
    const requires = opt("requires", (n, p) => this.namedMap(n, p, (x, q) => this.requiresEntry(x, q)));
    const accepts = opt("accepts", (n, p) => this.namedMap(n, p, dims));
    const yields = opt("yields", (n, p) => this.namedMap(n, p, dims));
    const shapeCount = (s: Read<unknown[] | undefined>) => (s === BAD ? 1 : (s?.length ?? 0));
    if (shapeCount(accepts) + shapeCount(yields) === 0) {
      this.problem(keyPath(at, "accepts"), "missing_key", "a contract has at least one shape");
    }
    if ([name, label, description, params, forSome, lets, rules, requires, accepts, yields].includes(BAD)) return BAD;
    return {
      ...(name === undefined ? {} : { name: { value: name as string, at: nameAt } }),
      ...(label === undefined ? {} : { label: label as At<Label> }),
      ...(description === undefined ? {} : { description: description as At<Description> }),
      params: params as Entry<MembershipTree>[] | undefined,
      forSome: (forSome ?? []) as Entry<MembershipTree>[],
      let: (lets ?? []) as Entry<LetTree>[],
      rules: (rules ?? []) as Entry<Expr>[],
      requires: (requires ?? []) as Entry<RequiresTree>[],
      accepts: (accepts ?? []) as Entry<Expr[]>[],
      yields: (yields ?? []) as Entry<Expr[]>[],
    };
  }

  invocation(node: YNode, at: Path): Read<InvocationTree> {
    const m = this.fixedMap(node, at, ["instance", "shapes"], []);
    if (m === BAD) return BAD;
    const i = m.get("instance");
    const instAt = keyPath(at, "instance");
    const instance = i === undefined ? undefined : this.name(i, i.kind === "str" ? i.value : "", instAt);
    const s = m.get("shapes");
    const shapes =
      s === undefined
        ? []
        : this.namedMap(s, keyPath(at, "shapes"), (n, p) => this.list(n, p, (x, q) => this.number(x, q)));
    if (instance === BAD || shapes === BAD) return BAD;
    return instance === undefined ? { at, shapes } : { at, instance: { value: instance, at: instAt }, shapes };
  }

  /** An instance's values, read on their own: their problems are the instance's, never this reader's. */
  instance(node: YNode, at: Path): InstanceTree {
    const own = new Reader();
    const values = own.namedMap(node, at, (x, q) => own.number(x, q));
    if (values === BAD || own.problems.length > 0) {
      return { ok: false, written: node, problems: sortProblems(own.problems) };
    }
    return { ok: true, values };
  }

  root(node: YNode): Read<CaseTree> {
    const m = this.fixedMap(node, CASE, ["contract", "instances", "invocations"], ["contract"]);
    if (m === BAD) return BAD;
    const c = m.get("contract");
    // Paths into the contract are contract-relative: its sections' keys, with no root.
    const contract = c === undefined ? BAD : this.contract(c, "");
    const i = m.get("instances");
    const instances =
      i === undefined ? undefined : this.namedMap(i, keyPath(CASE, "instances"), (n, p) => this.instance(n, p));
    const v = m.get("invocations");
    const invocations =
      v === undefined ? [] : this.namedMap(v, keyPath(CASE, "invocations"), (n, p) => this.invocation(n, p));
    if (contract === BAD || instances === BAD || invocations === BAD) return BAD;
    return { contract, instances, invocations };
  }
}

/**
 * Reads a case's text: the tree of the document, or read's problems, ordered by path then code. An instance's own
 * problems are kept in its {@link InstanceTree}, and are not the case's.
 *
 * @example
 * ```ts
 * const r = readCase("contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}}");
 * r.ok && r.tree.contract.accepts[0]?.name; // "a"
 * const i = readCase("contract: {params: {k: {domain: int}}, for_some: {}, accepts: {a: [k]}}\ninstances: {i: {k: two}}");
 * i.ok && i.tree.instances?.[0]?.value; // { ok: false, written: …, problems: [{ at: "$case.instances.i.k", code: "not_a_number", … }] }
 * readCase("a: 1\na: 2"); // { ok: false, problems: [{ at: "$case", code: "yaml", … }] }
 * ```
 */
export function readCase(text: string): ReadOutcome {
  return readCaseNode(readYaml(text));
}

/**
 * Reads a case document already read as YAML, or the failure of the YAML read, which is the case's `yaml` problem
 * at `$case`: the tree, or read's problems, as {@link readCase} gives them. A document assembled from parts, as the
 * conformance corpus keeps a case, is read so.
 *
 * @example
 * ```ts
 * const y = readYaml("contract: {for_some: {h: {domain: int}}, accepts: {a: [h]}}");
 * readCaseNode(y).ok; // true
 * readCaseNode({ message: "a key written twice" }); // { ok: false, problems: [{ at: "$case", code: "yaml", … }] }
 * ```
 */
export function readCaseNode(y: YNode | YamlFailure): ReadOutcome {
  if (isYamlFailure(y)) return { ok: false, problems: [{ at: CASE, code: "yaml", message: y.message }] };
  const reader = new Reader();
  const tree = reader.root(y);
  if (tree === BAD || reader.problems.length > 0) return { ok: false, problems: sortProblems(reader.problems) };
  return { ok: true, tree };
}
