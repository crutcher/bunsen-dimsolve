import { describe, expect, it } from "vitest";
import { isYamlFailure, readYaml, type YNode } from "./yaml.js";

function items(text: string): YNode[] {
  const y = readYaml(text);
  if (isYamlFailure(y) || y.kind !== "seq") throw new Error("not a list");
  return [...y.items];
}

describe("readYaml", () => {
  it("reads integers by the 1.2 core schema", () => {
    expect(items("[017, 0o17, 0x10, -3]")).toEqual([
      { kind: "int", value: 17n },
      { kind: "int", value: 15n },
      { kind: "int", value: 16n },
      { kind: "int", value: -3n },
    ]);
  });

  it("reads YAML 1.1's booleans as strings, and 1.2's as bools", () => {
    expect(items("[off, On, yes, y, true, null, 3/2]")).toEqual([
      { kind: "str", value: "off" },
      { kind: "str", value: "On" },
      { kind: "str", value: "yes" },
      { kind: "str", value: "y" },
      { kind: "bool", value: true },
      { kind: "null" },
      { kind: "str", value: "3/2" },
    ]);
  });

  it("keeps a float apart from an integer", () => {
    expect(items("[1.5, 1e3]").map((n) => n.kind)).toEqual(["float", "float"]);
  });

  it("refuses a key written twice, a non-core tag, and an integer beyond 2^53 - 1", () => {
    expect(isYamlFailure(readYaml("a: 1\na: 2"))).toBe(true);
    expect(isYamlFailure(readYaml("a: !mine 1"))).toBe(true);
    expect(isYamlFailure(readYaml("a: 9007199254740992"))).toBe(true);
    expect(isYamlFailure(readYaml("a: 9007199254740991"))).toBe(false);
    expect(isYamlFailure(readYaml("a: [1"))).toBe(true);
  });

  it("follows aliases, and refuses one inside the node it names", () => {
    expect(items("[&x 3, *x]")).toEqual([
      { kind: "int", value: 3n },
      { kind: "int", value: 3n },
    ]);
    expect(isYamlFailure(readYaml("&a [*a]"))).toBe(true);
  });
});
