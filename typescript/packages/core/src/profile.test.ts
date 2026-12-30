import * as fc from "fast-check";
import { describe, expect, it } from "vitest";
import {
  compareProfiles,
  EXTENSIONS,
  type Extension,
  LEVELS,
  type Profile,
  parseProfileLabel,
  profileLabel,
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
