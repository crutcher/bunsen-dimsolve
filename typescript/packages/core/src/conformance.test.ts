import { describe, expect, it } from "vitest";
import { runCorpus } from "./conformance.js";
import type { Profile } from "./profile.js";

const L0: Profile = { level: "L0", extensions: [] };
const FULL = { diagnostics: true, pruning: true };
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
    expect(r.counts).toEqual({ passed: 1, failed: 1, skipped: 1, malformed: 0 });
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
