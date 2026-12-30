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

/** The level each extension requires (spec/levels.md, Extensions): a profile has an extension only at that level or higher. */
export const EXTENSION_REQUIRES: Readonly<Record<Extension, Level>> = {
  monomial: "L2",
  latent: "L2",
  propagate: "L1",
  symbolic: "L2",
};

/**
 * Whether each of a profile's extensions has the level it requires ({@link EXTENSION_REQUIRES}).
 *
 * @example
 * ```ts
 * hasRequiredLevels({ level: "L2", extensions: ["latent"] }); // true
 * hasRequiredLevels({ level: "L1", extensions: ["latent"] }); // false: latent requires L2
 * ```
 */
export function hasRequiredLevels(p: Profile): boolean {
  return p.extensions.every((e) => levelRank(EXTENSION_REQUIRES[e]) <= levelRank(p.level));
}

/**
 * Whether profile `a` is **below** profile `b` (spec/levels.md, Language levels): its level is no higher, each of its
 * extensions is `b`'s too, and it is not `b` itself. A profile solves every contract a profile below it solves.
 * {@link withinProfile} is the same, with `b` itself included.
 *
 * @example
 * ```ts
 * const p = (l: string) => parseProfileLabel(l) as Profile;
 * isBelow(p("L2"), p("L2-latent")); // true
 * isBelow(p("L2"), p("L3")); // true
 * isBelow(p("L2-latent"), p("L3")); // false: L3 hasn't latent
 * isBelow(p("L2"), p("L2")); // false
 * ```
 */
export function isBelow(a: Profile, b: Profile): boolean {
  return withinProfile(a, b) && compareProfiles(a, b) !== 0;
}

/**
 * The profiles **immediately below** a profile (spec/levels.md, Language levels), in profile order: the one with each
 * of its extensions dropped, one at a time, and the one a level lower with all of its extensions, where they still
 * have the level they require. Among the profiles with their required levels, these are the ones below `p` with no
 * profile between them and `p`.
 *
 * @example
 * ```ts
 * const p = (l: string) => parseProfileLabel(l) as Profile;
 * immediatelyBelow(p("L5-latent")).map(profileLabel); // ["L4-latent", "L5"]
 * immediatelyBelow(p("L2-latent")).map(profileLabel); // ["L2"]: latent requires L2
 * immediatelyBelow(p("L0")); // []
 * ```
 */
export function immediatelyBelow(p: Profile): Profile[] {
  const out: Profile[] = p.extensions.map((e) => ({ level: p.level, extensions: p.extensions.filter((x) => x !== e) }));
  const rank = levelRank(p.level);
  if (rank > 0) {
    const lower: Profile = { level: LEVELS[rank - 1] as Level, extensions: [...p.extensions] };
    if (hasRequiredLevels(lower)) out.push(lower);
  }
  return out.sort(compareProfiles);
}

/**
 * Every profile within `outer` ({@link withinProfile}) whose extensions have the levels they require, in profile
 * order: the profiles an implementation of `outer` can run at.
 *
 * @example
 * ```ts
 * profilesWithin({ level: "L2", extensions: ["latent"] }).map(profileLabel); // ["L0", "L1", "L2", "L2-latent"]
 * ```
 */
export function profilesWithin(outer: Profile): Profile[] {
  const out: Profile[] = [];
  for (const level of LEVELS.slice(0, levelRank(outer.level) + 1)) {
    for (let mask = 0; mask < 1 << outer.extensions.length; mask++) {
      const extensions = outer.extensions.filter((_, i) => (mask & (1 << i)) !== 0);
      const p: Profile = { level, extensions: EXTENSIONS.filter((e) => extensions.includes(e)) };
      if (hasRequiredLevels(p)) out.push(p);
    }
  }
  return out.sort(compareProfiles);
}

/** The profile this implementation implements: L5, with the `latent` extension. */
export const IMPLEMENTED: Profile = { level: "L5", extensions: ["latent"] };
