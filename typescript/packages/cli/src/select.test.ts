import { describe, expect, it } from "vitest";
import {
  coversAnyTest,
  coversProfile,
  coversTest,
  parseGlob,
  parseSelector,
  type Selector,
  selectionFor,
  WHOLE,
} from "./select.js";

function sel(...texts: string[]): Selector[] {
  return texts.map((t) => {
    const s = parseSelector(t);
    if (typeof s === "string") throw new Error(s);
    return s;
  });
}

describe("parseGlob", () => {
  it("matches any text with *, slashes included, one character with ?, and either alternative with {a,b}", () => {
    const g = (glob: string) => parseGlob(glob) as RegExp;
    expect(g("l2/*").test("l2/cancelled_divisor")).toBe(true);
    expect(g("*").test("l2/rank")).toBe(true);
    expect(g("l?/rank").test("l2/rank")).toBe(true);
    expect(g("l?/rank").test("l10/rank")).toBe(false);
    expect(g("l{0,1}/{rank,rounds}").test("l1/rounds")).toBe(true);
    expect(g("l{0,1}/{rank,rounds}").test("l2/rounds")).toBe(false);
    expect(g("l{0,{1,2}}/x").test("l2/x")).toBe(true);
    expect(g("a.b+c(d)").test("a.b+c(d)")).toBe(true);
    expect(g("a.b").test("axb")).toBe(false);
    expect(g("l2").test("l2/rank")).toBe(false);
  });

  it("refuses an unclosed brace", () => {
    expect(parseGlob("l{0,1")).toMatch(/unclosed/);
  });
});

describe("parseSelector", () => {
  it("reads a glob, and a part after a colon", () => {
    expect(parseSelector("l2/*")).toMatchObject({ part: undefined });
    expect(parseSelector("l2/*:normalized")).toMatchObject({ part: { kind: "normalized" } });
    expect(parseSelector("l2/*:resolved")).toMatchObject({ part: { kind: "resolved" } });
    expect(parseSelector("l2/*:compiled")).toMatchObject({ part: { kind: "compiled" } });
    expect(parseSelector("l2/*:compiled/L5-latent")).toMatchObject({ part: { kind: "compiled", label: "L5-latent" } });
    expect(parseSelector("l2/*:tests")).toMatchObject({ part: { kind: "tests" } });
    const t = parseSelector("l2/*:tests/{a,b}*") as Selector;
    expect(t.part?.kind === "tests" && t.part.names?.test("bee")).toBe(true);
  });

  it("refuses a part it doesn't know", () => {
    expect(parseSelector("l2/*:witness")).toMatch(/is not normalized/);
    expect(parseSelector("l2/*:normalized/x")).toMatch(/is not normalized/);
    expect(parseSelector("l2/*:tests/{a")).toMatch(/unclosed/);
  });
});

describe("selectionFor", () => {
  it("covers every case whole with no selectors, and none that no selector matches", () => {
    expect(selectionFor("l2/rank", [])).toBe(WHOLE);
    expect(selectionFor("l2/rank", sel("l3/*"))).toBeUndefined();
    expect(selectionFor("l2/rank", sel("l2/*:normalized", "l2/rank"))).toBe(WHOLE);
  });

  it("covers the union of the parts that matching selectors name", () => {
    const s = selectionFor("l2/rank", sel("l2/*:compiled/L2", "l2/r*:tests/t?", "l3/*:resolved", "*:normalized"));
    if (s === undefined) throw new Error("no selection");
    expect([s.normalized, s.resolved, s.shared]).toEqual([true, false, true]);
    expect([coversProfile(s, "L2"), coversProfile(s, "L1")]).toEqual([true, false]);
    expect([coversTest(s, "t1"), coversTest(s, "t10"), coversAnyTest(s)]).toEqual([true, false, true]);
    const all = selectionFor("l2/rank", sel("l2/*:compiled/L2", "l2/*:compiled", "l2/*:tests"));
    expect(all !== undefined && [coversProfile(all, "L1"), coversTest(all, "any")]).toEqual([true, true]);
    const none = selectionFor("l2/rank", sel("l2/*:resolved"));
    expect(none !== undefined && [none.shared, coversAnyTest(none), coversProfile(none, "L2")]).toEqual([
      false,
      false,
      false,
    ]);
  });
});
