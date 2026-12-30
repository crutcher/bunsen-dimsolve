/**
 * Comparing results by structure (spec/format.md, Comparing results): numbers by value, maps by keys whatever
 * their order, lists in order, everything else exactly. Fields for information only are skipped, and so are the
 * parts an implementation doesn't guarantee: the reports without `diagnostics`, an instance's among them, whose
 * class alone is strict, the `pruned` marks without
 * `pruning`, the determination's `cases` without `stages`. An `x_` key is an implementation's own, and skipped, only
 * in a map whose keys the format fixes: never in one keyed by names, where a name may start with `x_`
 * ({@link keyedByName}).
 *
 * The stage files (spec/format.md, Stage files) are compared by {@link compareStageData}: by the same rules, and
 * by the order of each map's keys too, since a tree's normal form and a system's lists and maps are in orders the
 * format fixes. Their keys are names and paths, so none is skipped as an `x_` key.
 *
 * @module
 */
import { compareText } from "./path.js";
import { Rat } from "./rational.js";
import { type ResultData, type ResultMap, Written } from "./result.js";
import type { YNode } from "./yaml.js";

/** The guarantees a runner compares under (spec/stages.md, Outcomes and reports). */
export interface Guarantees {
  /** Whether the reports are the reference's. */
  readonly diagnostics: boolean;
  /** Whether the pruned template is the cover rule's. */
  readonly pruning: boolean;
  /** Whether the tree, the system and the reference determination are the reference's, and run loaded. */
  readonly stages: boolean;
}

/** One place where two results differ, at a dotted path into the result. */
export interface Difference {
  /** Where, as keys and `[i]` joined by `.`, with ` (key order)` after a map whose keys differ only in order. */
  readonly at: string;
  /** Where, as its steps: each a key, or `[i]` for a list's item. Empty at the root. */
  readonly path: readonly string[];
  /** Whether the difference is in the order of the keys of the map at {@link Difference.path}. */
  readonly keyOrder?: true;
  /** What the expected result holds there, as YAML flow text, or `(absent)`. */
  readonly expected: string;
  /** What the actual result holds there. */
  readonly actual: string;
}

/**
 * Converts a YAML node read from a result file to result data: an integer to a rational; other scalars as written.
 * A null or a float is kept as a string of its own, so that it never equals a result's value.
 */
export function yamlToData(n: YNode): ResultData {
  switch (n.kind) {
    case "int":
      return Rat.of(n.value);
    case "str":
      return n.value;
    case "bool":
      return n.value;
    case "null":
      return "\u0000null";
    case "float":
      return `\u0000float ${n.text}`;
    case "seq":
      return n.items.map(yamlToData);
    case "map": {
      const out: Record<string, ResultData> = {};
      for (const e of n.entries) out[e.text] = yamlToData(e.value);
      return out;
    }
  }
}

function asNumber(d: ResultData): Rat | undefined {
  if (d instanceof Rat) return d;
  return typeof d === "string" ? Rat.parse(d) : undefined;
}

function show(d: ResultData | undefined): string {
  if (d === undefined) return "(absent)";
  if (d instanceof Written) return show(yamlToData(d.node));
  if (d instanceof Rat) return d.toString();
  if (typeof d === "string") return JSON.stringify(d);
  if (typeof d === "boolean") return String(d);
  if (Array.isArray(d)) return `[${d.map(show).join(", ")}]`;
  return `{${Object.entries(d as ResultMap)
    .map(([k, v]) => `${k}: ${show(v)}`)
    .join(", ")}}`;
}

function isMap(d: ResultData | undefined): d is ResultMap {
  return (
    d !== undefined && typeof d === "object" && !(d instanceof Rat) && !(d instanceof Written) && !Array.isArray(d)
  );
}

/** Data as compared: a value kept as written is compared as the data a file that holds it reads as. */
function asRead(d: ResultData | undefined): ResultData | undefined {
  return d instanceof Written ? yamlToData(d.node) : d;
}

/** The keys of the map at `path` that are skipped, given the two maps and the guarantees. */
function skipped(path: readonly string[], e: ResultMap, a: ResultMap, g: Guarantees): Set<string> {
  const out = new Set<string>();
  const outcome = e.outcome ?? a.outcome;
  const [top, , third] = path;
  if (path.length === 0 && !g.diagnostics) out.add("problems");
  if (path.length === 1 && top === "determination") {
    if (outcome === "beyond_profile") for (const k of ["needs", "at"]) out.add(k);
    if (outcome === "undetermined" && !g.diagnostics) out.add("free");
    if (!g.stages) out.add("cases");
  }
  if (path.length === 2 && top === "instances") {
    // Only an instance's class is strict; the rest is its report. A vacuous refusal's `at` is for information only.
    if ((e.check ?? a.check) === "vacuous") out.add("at");
    if (!g.diagnostics) for (const k of ["problems", "check", "at", "value", "free"]) out.add(k);
  }
  if (path.length === 2 && top === "invocations" && outcome === "rejected" && !g.diagnostics) {
    for (const k of ["failures", "forced", "inadmissible"]) out.add(k);
  }
  if (path.length === 3 && top === "template" && third !== undefined && !g.pruning) out.add("pruned");
  return out;
}

/**
 * Whether the map at `path` in a result is keyed by names, rather than by keys the format fixes: the `instances`
 * and `invocations` maps, the signature's `params`, and an invocation's `witness`, `shapes` and `forced`. Such a
 * map has no `x_` key of an implementation's own.
 *
 * @example
 * ```ts
 * keyedByName(["invocations", "tiles_evenly", "witness"]); // true
 * keyedByName(["invocations", "tiles_evenly"]); // false: an invocation's outcome
 * ```
 */
export function keyedByName(path: readonly string[]): boolean {
  const [top, second, third] = path;
  if (path.length === 1) return top === "instances" || top === "invocations";
  if (path.length === 2) return top === "signature" && second === "params";
  if (path.length === 3) {
    return top === "invocations" && (third === "witness" || third === "shapes" || third === "forced");
  }
  return false;
}

/** How a comparison treats maps: which keys it skips, and whether their order counts. */
interface Mode {
  /** The keys skipped in the map at `path`. */
  readonly skip: (path: readonly string[], e: ResultMap, a: ResultMap) => Set<string>;
  /** Whether keys starting with `x_` are skipped in the map at `path`. */
  readonly extensions: (path: readonly string[]) => boolean;
  /** Whether the order of a map's keys counts. */
  readonly ordered: boolean;
}

function compareAt(
  written: ResultData | undefined,
  given: ResultData | undefined,
  path: string[],
  m: Mode,
  out: Difference[],
): void {
  const e = asRead(written);
  const a = asRead(given);
  const at = path.join(".") || "(root)";
  const differ = (): void => {
    out.push({ at, path, expected: show(e), actual: show(a) });
  };
  if (e === undefined || a === undefined) {
    if (e !== a) differ();
    return;
  }
  const ne = asNumber(e);
  const na = asNumber(a);
  if (ne !== undefined && na !== undefined) {
    if (!ne.equals(na)) differ();
    return;
  }
  if (Array.isArray(e) || Array.isArray(a)) {
    if (!Array.isArray(e) || !Array.isArray(a) || e.length !== a.length) {
      differ();
      return;
    }
    for (const [i, x] of e.entries()) compareAt(x, a[i], [...path, `[${i}]`], m, out);
    return;
  }
  if (isMap(e) || isMap(a)) {
    if (!isMap(e) || !isMap(a)) {
      differ();
      return;
    }
    const skip = m.skip(path, e, a);
    const extensions = m.extensions(path);
    const kept = (k: string) => !skip.has(k) && !(extensions && k.startsWith("x_"));
    const keys = [...new Set([...Object.keys(e), ...Object.keys(a)])].filter(kept).sort(compareText);
    for (const k of keys) compareAt(e[k], a[k], [...path, k], m, out);
    if (m.ordered) {
      const ek = Object.keys(e).filter(kept);
      const ak = Object.keys(a).filter(kept);
      if (ek.length === ak.length && ek.every((k) => k in a) && ek.some((k, i) => ak[i] !== k)) {
        out.push({
          at: `${path.join(".") || "(root)"} (key order)`,
          path,
          keyOrder: true,
          expected: ek.join(", "),
          actual: ak.join(", "),
        });
      }
    }
    return;
  }
  if (e !== a) differ();
}

/**
 * Compares an expected result with an actual one: the differences, none when they agree.
 *
 * @example
 * ```ts
 * compareResults({ value: "20/2", x_note: "a" }, { value: Rat.of(10n) }, { diagnostics: true, pruning: true, stages: true }); // []
 * ```
 */
export function compareResults(expected: ResultData, actual: ResultData, g: Guarantees): Difference[] {
  const out: Difference[] = [];
  const mode: Mode = {
    skip: (path, e, a) => skipped(path, e, a, g),
    extensions: (path) => !keyedByName(path),
    ordered: false,
  };
  compareAt(expected, actual, [], mode, out);
  return out;
}

/**
 * Compares an expected stage file with an actual one (spec/format.md, Stage files): as results are compared, and
 * by the order of each map's keys too. Without `diagnostics`, an invalid stage's `problems` are skipped, as a
 * result's are; nothing else is.
 *
 * @example
 * ```ts
 * compareStageData({ contract: { for_some: { b: {}, a: {} } } }, { contract: { for_some: { a: {}, b: {} } } }, g);
 * // [{ at: "contract.for_some (key order)", path: ["contract", "for_some"], keyOrder: true, expected: "b, a", actual: "a, b" }]
 * ```
 */
export function compareStageData(expected: ResultData, actual: ResultData, g: Guarantees): Difference[] {
  const out: Difference[] = [];
  const skip = (path: readonly string[]) => new Set(path.length === 0 && !g.diagnostics ? ["problems"] : []);
  compareAt(expected, actual, [], { skip, extensions: () => false, ordered: true }, out);
  return out;
}
