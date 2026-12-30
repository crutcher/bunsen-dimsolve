import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { compareStageData, isYamlFailure, type ResultMap, readYaml, yamlToData } from "@caliper-contracts/core";
import { describe, expect, it } from "vitest";
import { GUARANTEES, main, parseConformanceArgs, parseLabel } from "./main.js";

const CORPUS = resolve(dirname(fileURLToPath(import.meta.url)), "../../../../conformance");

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

/** A printed stage's data, less its invocations, which a corpus's stage file leaves to the tests. */
function lessInvocations(d: ResultMap): ResultMap {
  const { invocations: _, ...rest } = d;
  const system = rest.system as ResultMap | undefined;
  return system === undefined ? rest : { ...rest, system: lessInvocations(system) };
}

function sameStageFile(printed: string, expectedPath: string): void {
  const a = readYaml(printed);
  const e = readYaml(readFileSync(expectedPath, "utf8"));
  if (isYamlFailure(a) || isYamlFailure(e)) throw new Error("not YAML");
  const actual = lessInvocations(yamlToData(a) as ResultMap);
  expect(compareStageData(yamlToData(e), actual, GUARANTEES)).toEqual([]);
}

describe("caliper read and resolve", () => {
  it("prints a case folder's tree, with a comment naming its case", () => {
    const r = run("read", `${CORPUS}/levels/l0/rounds`);
    expect(r.code).toBe(0);
    expect(r.out.split("\n")[0]).toBe("# Read's output for rounds.");
    expect(r.out).toMatch(/\ninvocations: {fits: /);
    sameStageFile(r.out, `${CORPUS}/levels/l0/rounds/normalized.yaml`);
  });

  it("prints a case folder's system", () => {
    const r = run("resolve", `${CORPUS}/levels/l0/ground`);
    expect(r.code).toBe(0);
    expect(r.out.split("\n")[0]).toBe("# Resolve's output for ground.");
    sameStageFile(r.out, `${CORPUS}/levels/l0/ground/resolved.yaml`);
  });

  it("reads a case document's file as well as a case's folder", () => {
    const r = run("read", `${CORPUS}/levels/l0/ground/normalized.yaml`);
    expect(r.code).toBe(0);
    sameStageFile(r.out, `${CORPUS}/levels/l0/ground/normalized.yaml`);
  });

  it("prints read's problems, and no system, for a case read has problems with", () => {
    expect(run("read", `${CORPUS}/stages/read/malformed_positions`).out).toMatch(
      /^# Read's output for malformed_positions.\noutcome: invalid\n/,
    );
    const r = run("resolve", `${CORPUS}/stages/read/malformed_positions`);
    expect(r.code).toBe(1);
    expect(r.out).toBe("");
    expect(r.err).toMatch(/no resolve stage/);
  });

  it("refuses a wrong command line", () => {
    expect(run("read").code).toBe(2);
    expect(run("resolve", "a", "b").code).toBe(2);
  });
});

describe("caliper conformance", () => {
  it("checks the cases the selectors name, and refuses a selector that names none", () => {
    const r = run("conformance", CORPUS, "levels/l0/g*", "levels/l0/rounds:tests");
    expect(r.code, r.out).toBe(0);
    expect(r.out).toMatch(
      /\n2 cases: 2 passed, 0 differ, 0 malformed; 0 groups malformed; 0 profiles skipped; 0 levels checked, not proven \(up to L5-latent\)\n/,
    );
    const none = run("conformance", CORPUS, "nowhere/*");
    expect(none.code).toBe(2);
    expect(none.err).toMatch(/no case matches 'nowhere\/\*'/);
  });

  it("writes YAML for an agent", () => {
    const r = run("conformance", CORPUS, "levels/l0/ground", "--format", "yaml", "--only", "outcome");
    expect(r.code).toBe(0);
    expect(r.out).toMatch(/^# profile: L5-latent\n# guarantees: diagnostics, pruning, stages\n/);
    expect(r.out).toMatch(/\n# only: outcome\n\[\]\n/);
  });

  it("reads its options, and refuses a wrong one", () => {
    const a = parseConformanceArgs(["l2/*:compiled/L2", "--only", "report", "--only", "outcome", "--format", "yaml"]);
    expect(typeof a !== "string" && { n: a.selectors.length, only: a.only, format: a.format }).toEqual({
      n: 1,
      only: ["report", "outcome"],
      format: "yaml",
    });
    expect(parseConformanceArgs(["--only", "witness"])).toMatch(/--only takes a kind/);
    expect(parseConformanceArgs(["--format", "json"])).toMatch(/text or yaml/);
    expect(parseConformanceArgs(["--format", "yaml", "--format", "text"])).toMatch(/twice/);
    expect(parseConformanceArgs(["--bless"])).toMatch(/not an option/);
    expect(parseConformanceArgs(["l2/x:witness"])).toMatch(/is not normalized, resolved/);
    expect(run("conformance", CORPUS, "--only", "witness").code).toBe(2);
  });
});

describe("parseLabel", () => {
  it("reads a label, and refuses one out of order", () => {
    expect(parseLabel("L5-latent")).toEqual({ level: "L5", extensions: ["latent"] });
    expect(parseLabel("latent-L5")).toBeUndefined();
  });
});
