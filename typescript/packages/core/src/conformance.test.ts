import { describe, expect, it } from "vitest";
import { runCorpus } from "./conformance.js";
import type { Profile } from "./profile.js";

const L0: Profile = { level: "L0", extensions: [] };
const FULL = { diagnostics: true, pruning: true, stages: false };
const CASE = "contract: {for_some: {b: {domain: int}}, accepts: {x: [b]}}\ninvocations: {i: {shapes: {x: [3]}}}";
const RESULT = `profile: {level: L0, extensions: []}
outcome: valid
signature: {params: {}, rules: [], requires: []}
determination: {outcome: solvable}
template: {implied: [], determinacy: [], call: []}
invocations: {i: {outcome: accepted, witness: {b: 3}, shapes: {x: [3]}}}
`;

describe("runCorpus", () => {
  it("passes a matching result, fails a differing one, and skips one beyond the profile", () => {
    const r = runCorpus(
      [
        { path: "t/a.yaml", text: CASE },
        { path: "t/a.L0.result.yaml", text: RESULT },
        { path: "t/b.yaml", text: CASE },
        { path: "t/b.L0.result.yaml", text: RESULT.replace("{b: 3}", "{b: 4}") },
        { path: "t/b.L5-latent.result.yaml", text: "profile: {level: L5, extensions: [latent]}" },
        { path: "README.md", text: "" },
      ],
      L0,
      FULL,
    );
    expect(r.counts).toEqual({ passed: 1, failed: 1, skipped: 1, malformed: 0, stagesPassed: 0, stagesFailed: 0 });
    const failed = r.results.find((x) => x.status === "failed");
    expect(failed?.status === "failed" && failed.differences.map((d) => d.at)).toEqual(["invocations.i.witness.b"]);
  });

  it("reports a malformed corpus: a label that doesn't match, a result with no case, a case with no result", () => {
    const r = runCorpus(
      [
        { path: "a.yaml", text: CASE },
        { path: "a.L1.result.yaml", text: RESULT },
        { path: "lost.L0.result.yaml", text: RESULT },
        { path: "alone.yaml", text: CASE },
      ],
      L0,
      FULL,
    );
    expect(r.malformed).toEqual([
      "a.L1.result.yaml: its label L1 doesn't match its profile, L0",
      "lost.L0.result.yaml: its case lost.yaml is missing",
      "alone.yaml: the case has no result",
    ]);
  });
});

describe("runCorpus by stages", () => {
  const STAGED = { diagnostics: true, pruning: true, stages: true };
  const READ = `# Read's output for a.yaml.
contract:
  for_some: {b: {domain: int}}
  accepts: {x: [b]}
invocations: {i: {shapes: {x: [3]}}}
`;
  const RESOLVE = `# Resolve's output for a.yaml.
outcome: valid
system:
  params: {}
  variables: {b: {domain: int}}
  accepts: {x: 1}
  syms: []
  terms: {}
  yields: {}
  equations: [{at: "contract.accepts.x[0]", left: {given: "contract.accepts.x[0]"}, right: b}]
  divisions: []
  checks:
    - {at: "contract.accepts.x[0]", of: {given: "contract.accepts.x[0]"}, membership: {domain: int, ge: 1}}
    - {at: contract.for_some.b, of: b, membership: {domain: int}}
  requirements: []
  invocations: {i: {shapes: {x: [3]}}}
`;
  const STAGED_RESULT = RESULT.replace(
    "determination: {outcome: solvable}",
    'determination: {outcome: solvable, cases: [{bindings: [{unknown: b, at: "contract.accepts.x[0]", round: 0}], checks: []}]}',
  );
  const corpus = (extra: Record<string, string>) =>
    Object.entries({
      "t/a.yaml": CASE,
      "t/a.read.yaml": READ,
      "t/a.resolve.yaml": RESOLVE,
      "t/a.L0.result.yaml": STAGED_RESULT,
      ...extra,
    })
      .filter(([, text]) => text !== "")
      .map(([path, text]) => ({ path, text }));

  it("checks each stage file, and runs each result from the system file", () => {
    const r = runCorpus(corpus({}), L0, STAGED);
    expect(r.counts).toEqual({ passed: 1, failed: 0, skipped: 0, malformed: 0, stagesPassed: 2, stagesFailed: 0 });
    expect(r.stageFiles.map((s) => s.file)).toEqual(["t/a.read.yaml", "t/a.resolve.yaml"]);
  });

  it("compares the determination's cases, and nothing of the stage files, without stages", () => {
    const r = runCorpus(corpus({ "t/a.read.yaml": "", "t/a.resolve.yaml": "" }), L0, FULL);
    expect(r.counts).toEqual({ passed: 1, failed: 0, skipped: 0, malformed: 0, stagesPassed: 0, stagesFailed: 0 });
  });

  it("runs from the system as the file holds it, not as the case resolves", () => {
    const r = runCorpus(
      corpus({
        "t/a.resolve.yaml": RESOLVE.replace("membership: {domain: int}}", "membership: {domain: int, ge: 5}}").replace(
          "b: {domain: int}}",
          "b: {domain: int, ge: 5}}",
        ),
      }),
      L0,
      STAGED,
    );
    expect(r.stageFiles.map((s) => s.status)).toEqual(["passed", "failed"]);
    const failed = r.results.find((x) => x.status === "failed");
    expect(failed?.status === "failed" && failed.differences.map((d) => d.at)).toContain("invocations.i.outcome");
  });

  it("reports a stage file that differs, and a system file it can't load", () => {
    const r = runCorpus(
      corpus({
        "t/a.read.yaml": READ.replace("x: [b]", "x: [(+ b 0)]"),
        "t/a.resolve.yaml": RESOLVE.replace("right: b", "right: z"),
      }),
      L0,
      STAGED,
    );
    expect(r.stageFiles.map((s) => s.status)).toEqual(["failed", "failed"]);
    const failed = r.results.find((x) => x.status === "failed");
    expect(failed?.status === "failed" && failed.differences[0]?.actual).toMatch(/can't be loaded/);
  });

  it("reports a case without its stage files, and a stage file without its case, as malformed", () => {
    const r = runCorpus(corpus({ "t/a.read.yaml": "", "t/b.resolve.yaml": RESOLVE }), L0, STAGED);
    expect(r.malformed).toEqual(["t/a.yaml: the case has no t/a.read.yaml", "t/b.resolve.yaml: its case is missing"]);
  });

  it("gives an invalid case's result from the problems its stage file gives", () => {
    const bad = "contract: {for_some: {b: {domain: 5}}, accepts: {x: [b]}}";
    const r = runCorpus(
      corpus({
        "t/a.yaml": bad,
        "t/a.read.yaml": "outcome: invalid\nproblems: [{at: contract.for_some.b.domain, code: wrong_kind}]\n",
        "t/a.resolve.yaml": "",
        "t/a.L0.result.yaml":
          "profile: {level: L0, extensions: []}\noutcome: invalid\nproblems: [{at: contract.for_some.b.domain, code: wrong_kind}]\n",
      }),
      L0,
      STAGED,
    );
    expect(r.counts).toEqual({ passed: 1, failed: 0, skipped: 0, malformed: 0, stagesPassed: 1, stagesFailed: 0 });
  });

  it("reports a resolve stage file beside a read stage file that holds problems as malformed", () => {
    const r = runCorpus(
      corpus({
        "t/a.yaml": "contract: {for_some: {b: {domain: 5}}, accepts: {x: [b]}}",
        "t/a.read.yaml": "outcome: invalid\nproblems: [{at: contract.for_some.b.domain, code: wrong_kind}]\n",
        "t/a.L0.result.yaml":
          "profile: {level: L0, extensions: []}\noutcome: invalid\nproblems: [{at: contract.for_some.b.domain, code: wrong_kind}]\n",
      }),
      L0,
      STAGED,
    );
    expect(r.malformed).toEqual(["t/a.resolve.yaml: read has problems, so there is no resolve stage"]);
  });
});
