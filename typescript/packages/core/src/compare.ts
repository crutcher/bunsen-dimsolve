/**
 * Comparing results by structure (spec/format.md, Comparing results): numbers by value, maps by keys whatever
 * their order, lists in order, everything else exactly. Fields for information only and `x_` keys are skipped, and
 * so are the parts an implementation doesn't guarantee: the reports without `diagnostics`, the `pruned` marks
 * without `pruning`.
 *
 * @module
 */
import { compareText } from "./path.js";
import { Rat } from "./rational.js";
import type { ResultData, ResultMap } from "./result.js";
import type { YNode } from "./yaml.js";

/** The guarantees a runner compares under (spec/stages.md, Outcomes and reports). */
export interface Guarantees {
  /** Whether the reports are the reference's. */
  readonly diagnostics: boolean;
  /** Whether the pruned template is the cover rule's. */
  readonly pruning: boolean;
}

/** One place where two results differ, at a dotted path into the result. */
export interface Difference {
  /** Where, as keys and `[i]` joined by `.`. */
  readonly at: string;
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
  if (d instanceof Rat) return d.toString();
  if (typeof d === "string") return JSON.stringify(d);
  if (typeof d === "boolean") return String(d);
  if (Array.isArray(d)) return `[${d.map(show).join(", ")}]`;
  return `{${Object.entries(d as ResultMap)
    .map(([k, v]) => `${k}: ${show(v)}`)
    .join(", ")}}`;
}

function isMap(d: ResultData | undefined): d is ResultMap {
  return d !== undefined && typeof d === "object" && !(d instanceof Rat) && !Array.isArray(d);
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
    // Compared only under `stages`, which this implementation doesn't make.
    out.add("cases");
  }
  if (path.length === 2 && top === "instances") {
    if (outcome === "vacuous") out.add("at");
    if (!g.diagnostics) for (const k of ["check", "at", "value", "free"]) out.add(k);
  }
  if (path.length === 2 && top === "invocations" && outcome === "rejected" && !g.diagnostics) {
    for (const k of ["failures", "forced", "inadmissible"]) out.add(k);
  }
  if (path.length === 3 && top === "template" && third !== undefined && !g.pruning) out.add("pruned");
  return out;
}

function compareAt(
  e: ResultData | undefined,
  a: ResultData | undefined,
  path: string[],
  g: Guarantees,
  out: Difference[],
): void {
  const at = path.join(".") || "(root)";
  const differ = (): void => {
    out.push({ at, expected: show(e), actual: show(a) });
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
    for (const [i, x] of e.entries()) compareAt(x, a[i], [...path, `[${i}]`], g, out);
    return;
  }
  if (isMap(e) || isMap(a)) {
    if (!isMap(e) || !isMap(a)) {
      differ();
      return;
    }
    const skip = skipped(path, e, a, g);
    const keys = [...new Set([...Object.keys(e), ...Object.keys(a)])].sort(compareText);
    for (const k of keys) {
      if (k.startsWith("x_") || skip.has(k)) continue;
      compareAt(e[k], a[k], [...path, k], g, out);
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
 * compareResults({ value: "20/2", x_note: "a" }, { value: Rat.of(10n) }, { diagnostics: true, pruning: true }); // []
 * ```
 */
export function compareResults(expected: ResultData, actual: ResultData, g: Guarantees): Difference[] {
  const out: Difference[] = [];
  compareAt(expected, actual, [], g, out);
  return out;
}
