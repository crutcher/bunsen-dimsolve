/**
 * A determination's outcome in a few words, as the site shows it next to a profile: the words, and the kind of
 * verdict, which picks its colour. Pure: the theme's components use it in the browser, and the build's pages in
 * Node.
 *
 * @module
 */

/** A determination, as a result or `compiled.yaml` writes it: the parts a verdict reads. */
export interface DeterminationLike {
  readonly outcome: string;
  readonly needs?: { readonly level: string; readonly extensions: readonly string[] };
  readonly free?: readonly string[];
}

/** A verdict: `ok`, solvable; `up`, beyond profile; `no`, anything else. */
export interface Verdict {
  readonly kind: "ok" | "up" | "no";
  readonly text: string;
}

/**
 * The verdict of a determination at the profile labelled `at`: `solvable at L4`; `needs L4`, or `needs latent` where
 * only an extension is missing; `undetermined: h free`.
 *
 * @example
 * ```ts
 * verdict({ outcome: "beyond_profile", needs: { level: "L4", extensions: [] } }, "L3"); // { kind: "up", text: "needs L4" }
 * ```
 */
export function verdict(d: DeterminationLike, at: string): Verdict {
  if (d.outcome === "solvable") return { kind: "ok", text: `solvable at ${at}` };
  if (d.outcome === "beyond_profile" && d.needs !== undefined) {
    const more = d.needs.extensions.join(" + ");
    const level = d.needs.level === at.split("-")[0] && more !== "" ? "" : d.needs.level;
    return { kind: "up", text: `needs ${[level, more].filter((x) => x !== "").join(" + ")}` };
  }
  if (d.outcome === "undetermined") {
    const free = d.free ?? [];
    return { kind: "no", text: free.length === 0 ? "undetermined" : `undetermined: ${free.join(", ")} free` };
  }
  return { kind: "no", text: d.outcome };
}
