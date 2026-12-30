import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import {
  compareProfiles,
  EXTENSIONS,
  type Extension,
  hasRequiredLevels,
  immediatelyBelow,
  isBelow,
  LEVELS,
  type Profile,
  parseProfileLabel,
  profileLabel,
  profilesWithin,
  withinProfile,
} from "./profile.js";

const arbProfile: fc.Arbitrary<Profile> = fc.record({
  level: fc.constantFrom(...LEVELS),
  extensions: fc.subarray([...EXTENSIONS]) as fc.Arbitrary<Extension[]>,
});

describe("parseProfileLabel", () => {
  it("reads back every profile's label", async () => {
    await fc.assert(
      fc.property(arbProfile, (p) => {
        expect(parseProfileLabel(profileLabel(p))).toEqual(p);
      }),
      { numRuns: 300 },
    );
  });

  it("refuses a word that is not a label, or a label's extensions out of order", () => {
    for (const w of ["", "L6", "l2", "L2-", "L2-fast", "latent-L2", "L2-symbolic-latent", "L2-latent-latent"]) {
      expect(parseProfileLabel(w), w).toBeUndefined();
    }
  });
});

describe("compareProfiles", () => {
  it("orders by level, then by extensions, fewer first, then by each extension's place", () => {
    const labels = ["L5-latent", "L2", "L5", "L2-latent-symbolic", "L2-monomial", "L2-latent", "L2-monomial-latent"];
    const sorted = labels.map((l) => parseProfileLabel(l) as Profile).sort(compareProfiles);
    expect(sorted.map(profileLabel)).toEqual([
      "L2",
      "L2-monomial",
      "L2-latent",
      "L2-monomial-latent",
      "L2-latent-symbolic",
      "L5",
      "L5-latent",
    ]);
  });

  it("is a total order: antisymmetric, and 0 only for the same profile", async () => {
    await fc.assert(
      fc.property(arbProfile, arbProfile, (a, b) => {
        expect(Math.sign(compareProfiles(a, b)) + Math.sign(compareProfiles(b, a))).toBe(0);
        expect(compareProfiles(a, b) === 0).toBe(profileLabel(a) === profileLabel(b));
      }),
      { numRuns: 300 },
    );
  });
});

/** Every profile whose extensions have the levels they require, in profile order. */
const EVERY = profilesWithin({ level: "L5", extensions: [...EXTENSIONS] });

/** A profile whose extensions have the levels they require. */
const arbRequired: fc.Arbitrary<Profile> = fc.constantFrom(...EVERY);

const label = (l: string) => parseProfileLabel(l) as Profile;

describe("isBelow", () => {
  it("is the spec's examples: L2 is below L2 + latent and L3, and neither of those is below the other", () => {
    expect(isBelow(label("L2"), label("L2-latent"))).toBe(true);
    expect(isBelow(label("L2"), label("L3"))).toBe(true);
    expect(isBelow(label("L2-latent"), label("L3"))).toBe(false);
    expect(isBelow(label("L3"), label("L2-latent"))).toBe(false);
    expect(isBelow(label("L2"), label("L2"))).toBe(false);
  });

  it("is a strict partial order: irreflexive, antisymmetric and transitive", async () => {
    await fc.assert(
      fc.property(arbProfile, arbProfile, arbProfile, (a, b, c) => {
        expect(isBelow(a, a)).toBe(false);
        expect(isBelow(a, b) && isBelow(b, a)).toBe(false);
        if (isBelow(a, b) && isBelow(b, c)) expect(isBelow(a, c)).toBe(true);
      }),
      { numRuns: 2000 },
    );
  });

  it("is within, less the profile itself, and puts a profile below another before it in profile order", async () => {
    await fc.assert(
      fc.property(arbProfile, arbProfile, (a, b) => {
        expect(isBelow(a, b)).toBe(withinProfile(a, b) && profileLabel(a) !== profileLabel(b));
        if (isBelow(a, b)) expect(compareProfiles(a, b)).toBeLessThan(0);
      }),
      { numRuns: 1000 },
    );
  });
});

describe("immediatelyBelow", () => {
  it("is the spec's examples: L5 + latent has L5 and L4 + latent, L2 + latent only L2, and L0 none", () => {
    expect(immediatelyBelow(label("L5-latent")).map(profileLabel)).toEqual(["L4-latent", "L5"]);
    expect(immediatelyBelow(label("L2-latent")).map(profileLabel)).toEqual(["L2"]);
    expect(immediatelyBelow(label("L0"))).toEqual([]);
    expect(immediatelyBelow(label("L1-propagate")).map(profileLabel)).toEqual(["L1"]);
    expect(immediatelyBelow(label("L2-propagate")).map(profileLabel)).toEqual(["L1-propagate", "L2"]);
    expect(immediatelyBelow(label("L3-latent-symbolic")).map(profileLabel)).toEqual([
      "L2-latent-symbolic",
      "L3-latent",
      "L3-symbolic",
    ]);
  });

  it("gives profiles below it, with their required levels, in profile order", async () => {
    await fc.assert(
      fc.property(arbRequired, (p) => {
        const below = immediatelyBelow(p);
        for (const q of below) {
          expect(isBelow(q, p)).toBe(true);
          expect(hasRequiredLevels(q)).toBe(true);
        }
        expect(below.map(profileLabel)).toEqual([...below].sort(compareProfiles).map(profileLabel));
      }),
      { numRuns: 1000 },
    );
  });

  it("is the covering relation of below: q is immediately below p when no profile is between them", async () => {
    await fc.assert(
      fc.property(arbRequired, arbRequired, (p, q) => {
        const between = EVERY.some((r) => isBelow(q, r) && isBelow(r, p));
        const immediate = immediatelyBelow(p).some((x) => profileLabel(x) === profileLabel(q));
        expect(immediate).toBe(isBelow(q, p) && !between);
      }),
      { numRuns: 3000 },
    );
  });

  it("reaches every profile below p, by steps down", async () => {
    await fc.assert(
      fc.property(arbRequired, arbRequired, (p, q) => {
        const reached = new Set<string>();
        const walk = (x: Profile) => {
          for (const y of immediatelyBelow(x)) {
            if (!reached.has(profileLabel(y))) {
              reached.add(profileLabel(y));
              walk(y);
            }
          }
        };
        walk(p);
        expect(reached.has(profileLabel(q))).toBe(isBelow(q, p));
      }),
      { numRuns: 1000 },
    );
  });
});

describe("profilesWithin", () => {
  it("gives every profile within the outer one with its required levels, each once, in profile order", async () => {
    expect(profilesWithin(label("L5-latent")).map(profileLabel)).toEqual([
      "L0",
      "L1",
      "L2",
      "L2-latent",
      "L3",
      "L3-latent",
      "L4",
      "L4-latent",
      "L5",
      "L5-latent",
    ]);
    await fc.assert(
      fc.property(arbProfile, arbProfile, (outer, p) => {
        const within = profilesWithin(outer).map(profileLabel);
        expect(new Set(within).size).toBe(within.length);
        expect(within.includes(profileLabel(p))).toBe(withinProfile(p, outer) && hasRequiredLevels(p));
      }),
      { numRuns: 1000 },
    );
  });
});
