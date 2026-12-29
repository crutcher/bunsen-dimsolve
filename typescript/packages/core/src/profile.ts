/**
 * Levels, extensions and profiles (spec/levels.md), and a result's label (conformance/README.md).
 *
 * @module
 */

/** The language levels, cumulative, in order. */
export const LEVELS = ["L0", "L1", "L2", "L3", "L4", "L5"] as const;

/** A language level. */
export type Level = (typeof LEVELS)[number];

/** The extensions, in the order of levels.md's table, which a label follows. */
export const EXTENSIONS = ["monomial", "latent", "propagate", "symbolic"] as const;

/** An extension. */
export type Extension = (typeof EXTENSIONS)[number];

/** A profile: a level, and the extensions on top of it, in {@link EXTENSIONS} order, each once. */
export interface Profile {
  /** The level. */
  readonly level: Level;
  /** The extensions, in {@link EXTENSIONS} order. */
  readonly extensions: readonly Extension[];
}

/** The rank of a level: 0 for L0, up to 5 for L5. */
export function levelRank(level: Level): number {
  return LEVELS.indexOf(level);
}

/** Whether a word is a level. */
export function isLevel(word: string): word is Level {
  return (LEVELS as readonly string[]).includes(word);
}

/** Whether a word is an extension. */
export function isExtension(word: string): word is Extension {
  return (EXTENSIONS as readonly string[]).includes(word);
}

/**
 * A profile's label, as a result's file name gives it: the level, then each extension in order, joined by `-`.
 *
 * @example
 * ```ts
 * profileLabel({ level: "L5", extensions: ["latent"] }); // "L5-latent"
 * ```
 */
export function profileLabel(p: Profile): string {
  const exts = EXTENSIONS.filter((e) => p.extensions.includes(e));
  return [p.level, ...exts].join("-");
}

/**
 * Whether profile `inner` is within `outer`: its level is no higher, and each of its extensions is among
 * `outer`'s.
 *
 * @example
 * ```ts
 * withinProfile({ level: "L0", extensions: [] }, { level: "L2", extensions: [] }); // true
 * ```
 */
export function withinProfile(inner: Profile, outer: Profile): boolean {
  return (
    levelRank(inner.level) <= levelRank(outer.level) && inner.extensions.every((e) => outer.extensions.includes(e))
  );
}

/** The profile this implementation implements: L5, with the `latent` extension. */
export const IMPLEMENTED: Profile = { level: "L5", extensions: ["latent"] };
