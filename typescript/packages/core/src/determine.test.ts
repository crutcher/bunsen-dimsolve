import { describe, expect, it } from "vitest";
import { determine } from "./determine.js";
import type { Profile } from "./profile.js";
import { resolvedCase } from "./testing/cases.js";

const L0: Profile = { level: "L0", extensions: [] };

function bindings(text: string): string[] {
  const d = determine(resolvedCase(text).system, L0);
  if (d.outcome !== "solvable") throw new Error(d.outcome);
  return d.reference.bindings.map((b) => `${b.round} ${b.variable} ${b.at}`);
}

describe("determine at L0", () => {
  it("reads directly in round 0, from the first dim in path order", () => {
    expect(bindings("contract: {for_some: {b: {domain: int}}, accepts: {x: [b], a: [b]}}")).toEqual([
      "0 b contract.accepts.a[0]",
    ]);
  });

  it("binds by equality rules in rounds, either side, through syms, first rule in path order", () => {
    const text = `
contract:
  for_some: {b: {domain: int}, c: {domain: int}, n: {domain: int}, w: {domain: int}}
  let: {twice_n: (* 2 n)}
  rules:
    wide: (= twice_n w)
    half: (= (+ b c) n)
    same: (= w (* 2 (+ b c)))
  accepts: {x: [b, c, (+ b c)]}
`;
    // spec/levels.md, L0: `same` reads only b and c, bound in round 0, so it binds w in round 1, before `wide`.
    expect(bindings(text)).toEqual([
      "0 b contract.accepts.x[0]",
      "0 c contract.accepts.x[1]",
      "1 n contract.rules.half",
      "1 w contract.rules.same",
    ]);
  });

  it("binds only from variables bound in earlier rounds", () => {
    const text = `
contract:
  for_some: {b: {domain: int}, n: {domain: int}, w: {domain: int}}
  rules: {a_w: (= w (+ n 1)), b_n: (= n b)}
  accepts: {x: [b]}
`;
    expect(bindings(text)).toEqual(["0 b contract.accepts.x[0]", "1 n contract.rules.b_n", "2 w contract.rules.a_w"]);
  });

  it("is beyond L0 for an unknown it can't bind, for a later operator, and for a latent variable", () => {
    const sys = (t: string) => resolvedCase(t).system;
    const inversion = determine(sys("contract: {for_some: {h: {domain: int}}, accepts: {a: [(+ h 1)]}}"), L0);
    expect(inversion).toMatchObject({ outcome: "beyond_profile", needs: { level: "L1" } });
    const later = determine(sys("contract: {for_some: {h: {domain: int}}, accepts: {a: [h, (abs h)]}}"), L0);
    expect(later).toMatchObject({ outcome: "beyond_profile", needs: { level: "L4" }, at: "contract.accepts.a[1]" });
    const latent = determine(sys("contract: {for_some: {h: {domain: int, latent: true}}, accepts: {a: [h]}}"), L0);
    expect(latent).toMatchObject({ outcome: "beyond_profile", needs: { level: "L2", extensions: ["latent"] } });
  });
});
