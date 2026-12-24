import { describe, expect, it } from "vitest";
import { acceptPath, CASE, CONTRACT, compareText, itemPath, keyPath, termPath, valuesPath } from "./path.js";

describe("paths", () => {
  it("roots a contract path at its section, and a path outside the contract at $", () => {
    expect(keyPath("", "accepts")).toBe("accepts");
    expect(itemPath(keyPath("accepts", "a"), 1)).toBe("accepts.a[1]");
    expect(keyPath(keyPath("let", "tile2"), "be")).toBe("let.tile2.be");
    expect(keyPath(CASE, "instances")).toBe("$case.instances");
    expect(CONTRACT).toBe("$case.contract");
    expect(acceptPath("x", 0)).toBe("$accept.x[0]");
    expect(valuesPath("tile")).toBe("$values.tile");
  });

  it("tags each term step with its operator", () => {
    expect(termPath(termPath("accepts.a[1]", "$add", 0), "$mul", 1)).toBe("accepts.a[1].$add[0].$mul[1]");
    expect(termPath(termPath("x", "$if", 0), "$gt", 0)).toBe("x.$if[0].$gt[0]");
  });

  it("orders a path outside the contract before every contract path, and a term before its steps", () => {
    expect(["accepts.a[0]", "$case.instances.i", "accepts.a[0].$add[0]", "$accept.a[0]"].sort(compareText)).toEqual([
      "$accept.a[0]",
      "$case.instances.i",
      "accepts.a[0]",
      "accepts.a[0].$add[0]",
    ]);
  });
});
