/**
 * Reading YAML by spec/format.md's rules (Reading YAML): the YAML 1.2 core schema, only the core tags, an
 * integer within ±(2⁵³ − 1), a key written twice refused, anchors and aliases allowed.
 *
 * The `yaml` package parses the text; this module applies the rules to its node tree, and gives a {@link YNode}
 * tree that keeps what the format's positions need to tell apart: an integer from a float, a string from a bool
 * or a null. Any text these rules refuse is one {@link YamlFailure}: the case's `yaml` problem, at `(root)`.
 *
 * @module
 */
import { type Document, isAlias, isMap, isScalar, isSeq, parseDocument, type Scalar } from "yaml";
import { BOUND } from "./rational.js";

/** A YAML node, as the core schema reads it. */
export type YNode =
  | { readonly kind: "null" }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "int"; readonly value: bigint }
  | { readonly kind: "float"; readonly text: string }
  | { readonly kind: "str"; readonly value: string }
  | { readonly kind: "seq"; readonly items: readonly YNode[] }
  | { readonly kind: "map"; readonly entries: readonly YEntry[] };

/** One entry of a map, in the order written. */
export interface YEntry {
  /** The key, read as any scalar is. */
  readonly key: YNode;
  /** The key's text: a string key's value, or another scalar's source, as a path writes it. */
  readonly text: string;
  /** The value. */
  readonly value: YNode;
}

/** Why a text is not a YAML document these rules read. */
export interface YamlFailure {
  /** A message for a reader. */
  readonly message: string;
}

/** The largest integer a document may hold: 2⁵³ − 1, the bound on values ({@link BOUND}). */
export const MAX_INTEGER: bigint = BOUND;

const CORE = "tag:yaml.org,2002:";
const CORE_TAGS = new Set(["null", "bool", "int", "float", "str", "seq", "map"].map((t) => CORE + t));

class Refusal extends Error {}

class Reader {
  private readonly active = new Set<unknown>();
  private readonly doc: Document.Parsed;

  constructor(doc: Document.Parsed) {
    this.doc = doc;
  }

  node(n: unknown): YNode {
    if (isAlias(n)) {
      const target = n.resolve(this.doc);
      if (target === undefined) throw new Refusal(`the alias *${n.source} names no anchor`);
      if (this.active.has(target)) throw new Refusal(`the alias *${n.source} stands inside the node it names`);
      return this.node(target);
    }
    if (isScalar(n)) return this.scalar(n);
    if (isSeq(n)) {
      this.tag(n.tag);
      this.active.add(n);
      const items = n.items.map((x) => this.node(x));
      this.active.delete(n);
      return { kind: "seq", items };
    }
    if (isMap(n)) {
      this.tag(n.tag);
      this.active.add(n);
      const entries: YEntry[] = [];
      for (const pair of n.items) {
        const k = isAlias(pair.key) ? pair.key.resolve(this.doc) : pair.key;
        if (!isScalar(k)) throw new Refusal("a key is a scalar; this one is a list or a map");
        const key = this.scalar(k);
        const text = key.kind === "str" ? key.value : (k.source ?? String(k.value));
        entries.push({ key, text, value: this.node(pair.value) });
      }
      this.active.delete(n);
      return { kind: "map", entries };
    }
    // An empty document, or an empty value (`a:`), has no node: it is null.
    return { kind: "null" };
  }

  private tag(tag: string | undefined): void {
    if (tag !== undefined && !CORE_TAGS.has(tag)) throw new Refusal(`the tag ${tag} is not a core tag`);
  }

  private scalar(s: Scalar): YNode {
    this.tag(s.tag);
    const v = s.value;
    if (v === null || v === undefined) return { kind: "null" };
    if (typeof v === "boolean") return { kind: "bool", value: v };
    if (typeof v === "bigint") {
      if (v > MAX_INTEGER || v < -MAX_INTEGER) {
        throw new Refusal(`the integer ${s.source ?? v} is outside ±(2⁵³ − 1), the bound on values`);
      }
      return { kind: "int", value: v };
    }
    if (typeof v === "number") {
      // With intAsBigInt, a number is a float; under `!!int` a float spelling is refused by the parser.
      return { kind: "float", text: s.source ?? String(v) };
    }
    if (typeof v === "string") return { kind: "str", value: v };
    throw new Refusal(`a scalar of a kind the core schema doesn't give: ${String(v)}`);
  }
}

/**
 * Reads one YAML document by the format's rules: its node tree, or why it can't be read.
 *
 * @example
 * ```ts
 * readYaml("a: [017, 0o17, 0x10, off]");
 * // { kind: "map", entries: [{ text: "a", value: { kind: "seq", items: [17n, 15n, 16n, "off"] … } }] }
 * readYaml("a: 1\na: 2"); // { message: "…" }: a key written twice
 * ```
 */
export function readYaml(text: string): YNode | YamlFailure {
  let doc: Document.Parsed;
  try {
    doc = parseDocument(text, {
      version: "1.2",
      schema: "core",
      intAsBigInt: true,
      uniqueKeys: true,
      merge: false,
      prettyErrors: false,
    });
  } catch (e) {
    return { message: e instanceof Error ? e.message : String(e) };
  }
  const first = doc.errors[0] ?? doc.warnings[0];
  if (first !== undefined) return { message: first.message };
  try {
    return new Reader(doc).node(doc.contents);
  } catch (e) {
    if (e instanceof Refusal) return { message: e.message };
    throw e;
  }
}

/** Whether a read gave a failure rather than a node. */
export function isYamlFailure(r: YNode | YamlFailure): r is YamlFailure {
  return "message" in r;
}
