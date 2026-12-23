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

  it("evaluates operators and relations above L0 forward, over values bound", () => {
    const text = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}, n: {domain: int}}
  let: {big: (max h w)}
  rules: {tall: (>= h w), half: (= n (div h 2)), even: (= 0 (mod w 2))}
  accepts: {x: [h, w, big, (^ w 2), (if (> h 4) (abs (- h w)) 1)]}
`;
    expect(bindings(text)).toEqual([
      "0 h contract.accepts.x[0]",
      "0 w contract.accepts.x[1]",
      "1 n contract.rules.half",
    ]);
  });

  it("is beyond L0 for an unknown it can't bind, stuck on a term above the level, and for a latent variable", () => {
    const sys = (t: string) => resolvedCase(t).system;
    const inversion = determine(sys("contract: {for_some: {h: {domain: int}}, accepts: {a: [(+ h 1)]}}"), L0);
    expect(inversion).toMatchObject({ outcome: "beyond_profile", needs: { level: "L1" }, at: "contract.for_some.h" });
    const stuck = determine(sys("contract: {for_some: {h: {domain: int}}, accepts: {a: [(+ 1 (abs h))]}}"), L0);
    expect(stuck).toMatchObject({ outcome: "beyond_profile", needs: { level: "L4" }, at: "contract.accepts.a[0]/1" });
    const nested = `
contract:
  for_some: {h: {domain: int}, w: {domain: int}}
  let: {sq: (^ w 2)}
  rules: {r: (= h (abs sq))}
  accepts: {a: [h]}
`;
    expect(determine(sys(nested), L0)).toMatchObject({
      outcome: "beyond_profile",
      needs: { level: "L5" },
      at: "contract.let.sq",
    });
    const latent = determine(sys("contract: {for_some: {h: {domain: int, latent: true}}, accepts: {a: [h]}}"), L0);
    expect(latent).toMatchObject({ outcome: "beyond_profile", needs: { level: "L2", extensions: ["latent"] } });
  });

  it("checks every equation that binds nothing: dims, equality rules, and opened divisions' defining equations", () => {
    const text = `
contract:
  params: {t: {domain: int_ge_1}}
  for_some: {h: {domain: int}, w: {domain: int}}
  rules: {same: (= w h), fixed: (= t 4), two: (= (mod h 2) 0)}
  accepts: {x: [h, (+ h 1)]}
  yields: {y: [(ceil (/ w 2))]}
instances: {i: {t: 4}}
`;
    const d = determine(resolvedCase(text).system, L0);
    expect(d.outcome === "solvable" && d.reference.checks).toEqual([
      "contract.accepts.x[1]",
      "contract.rules.fixed",
      "contract.rules.two",
      "contract.rules.two/0/0",
      "contract.yields.y[0]/0",
    ]);
  });
});
