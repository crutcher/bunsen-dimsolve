/**
 * Helpers that read and resolve a case's text for tests, failing loudly when it is invalid. Test-only.
 *
 * @module
 */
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
