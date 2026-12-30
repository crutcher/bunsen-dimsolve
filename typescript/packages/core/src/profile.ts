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
 * Reads a profile's label, `L2` or `L5-latent`: the profile, or `undefined` for a word that is not a label, its
 * extensions out of order among them.
 *
 * @example
 * ```ts
 * parseProfileLabel("L5-latent"); // { level: "L5", extensions: ["latent"] }
 * parseProfileLabel("latent-L5"); // undefined
 * ```
 */
export function parseProfileLabel(label: string): Profile | undefined {
  const [level, ...rest] = label.split("-");
  if (level === undefined || !isLevel(level) || !rest.every(isExtension)) return undefined;
  const p: Profile = { level, extensions: rest as Extension[] };
  return profileLabel(p) === label ? p : undefined;
}

/**
 * Profile order (spec/format.md, A case's folder): by level, then by extensions, fewer first, and among as many,
 * by each extension's place in {@link EXTENSIONS}, in turn.
 *
 * @example
 * ```ts
 * const labels = ["L5-latent", "L2", "L5", "L2-latent"].map((l) => parseProfileLabel(l) as Profile);
 * labels.sort(compareProfiles).map(profileLabel); // ["L2", "L2-latent", "L5", "L5-latent"]
 * ```
 */
export function compareProfiles(a: Profile, b: Profile): number {
  const level = levelRank(a.level) - levelRank(b.level);
  if (level !== 0) return level;
  if (a.extensions.length !== b.extensions.length) return a.extensions.length - b.extensions.length;
  for (const [i, e] of a.extensions.entries()) {
    const d = EXTENSIONS.indexOf(e) - EXTENSIONS.indexOf(b.extensions[i] as Extension);
    if (d !== 0) return d;
  }
  return 0;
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
