/**
 * Helpers that read and resolve a case's text for tests, failing loudly when it is invalid. Test-only.
 *
 * @module
 */
import type { Rat } from "../rational.js";
import { readCase } from "../read.js";
import { type ResolvedCase, resolveCase } from "../resolve.js";

/** Reads and resolves a valid case; throws with its problems otherwise. */
export function resolvedCase(text: string): ResolvedCase {
  const r = readCase(text);
  if (!r.ok) throw new Error(`read: ${r.problems.map((p) => `${p.at} ${p.code}`).join(", ")}`);
  const s = resolveCase(r.tree);
  if (!s.ok) throw new Error(`resolve: ${s.problems.map((p) => `${p.at} ${p.code}`).join(", ")}`);
  return s.resolved;
}

/**
 * The same case with every variable public, so that a witness gives every variable's value: for laws that evaluate
 * the contract forward from the witness.
 */
export function allPublic(r: ResolvedCase): ResolvedCase {
  return { ...r, system: { ...r.system, variables: r.system.variables.map((v) => ({ ...v, witness: "public" })) } };
}

/** The parameter values of a case's first instance: none for a case with no instances, or an invalid first one. */
export function firstValues(r: ResolvedCase): Map<string, Rat> {
  const i = r.instances?.[0];
  return new Map(i?.kind === "values" ? [...i.values].map(([k, v]) => [k, v.value]) : []);
}
