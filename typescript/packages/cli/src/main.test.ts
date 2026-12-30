import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { compareStageData, isYamlFailure, readYaml, yamlToData } from "@caliper-contracts/core";
import { describe, expect, it } from "vitest";
import { GUARANTEES, main, parseLabel } from "./main.js";

const CORPUS = resolve(dirname(fileURLToPath(import.meta.url)), "../../../../conformance-v1");

function run(...args: string[]): { code: number; out: string; err: string } {
  let out = "";
  let err = "";
  const code = main(
    args,
    (s) => {
      out += s;
    },
    (s) => {
      err += s;
    },
  );
  return { code, out, err };
}

function sameStageFile(printed: string, expectedPath: string): void {
  const a = readYaml(printed);
  const e = readYaml(readFileSync(expectedPath, "utf8"));
  if (isYamlFailure(a) || isYamlFailure(e)) throw new Error("not YAML");
  expect(compareStageData(yamlToData(e), yamlToData(a), GUARANTEES)).toEqual([]);
}

describe("caliper read and resolve", () => {
  it("prints a case's tree file, with a comment naming its case", () => {
    const r = run("read", `${CORPUS}/l0/rounds.yaml`);
    expect(r.code).toBe(0);
    expect(r.out.split("\n")[0]).toBe("# Read's output for rounds.yaml.");
    sameStageFile(r.out, `${CORPUS}/l0/rounds.read.yaml`);
  });

  it("prints a case's system file", () => {
    const r = run("resolve", `${CORPUS}/examples/ground.yaml`);
    expect(r.code).toBe(0);
    expect(r.out.split("\n")[0]).toBe("# Resolve's output for ground.yaml.");
    sameStageFile(r.out, `${CORPUS}/examples/ground.resolve.yaml`);
  });

  it("prints read's problems, and no system, for a case read has problems with", () => {
    expect(run("read", `${CORPUS}/read/problems.yaml`).out).toMatch(
      /^# Read's output for problems.yaml.\noutcome: invalid\n/,
    );
    const r = run("resolve", `${CORPUS}/read/problems.yaml`);
    expect(r.code).toBe(1);
    expect(r.out).toBe("");
    expect(r.err).toMatch(/no resolve stage/);
  });

  it("refuses a wrong command line", () => {
    expect(run("read").code).toBe(2);
    expect(run("resolve", "a", "b").code).toBe(2);
  });
});

describe("parseLabel", () => {
  it("reads a label, and refuses one out of order", () => {
    expect(parseLabel("L5-latent")).toEqual({ level: "L5", extensions: ["latent"] });
    expect(parseLabel("latent-L5")).toBeUndefined();
  });
});
