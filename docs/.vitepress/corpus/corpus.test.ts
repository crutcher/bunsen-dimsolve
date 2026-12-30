// The corpus as the generated pages read it, and the text helpers they share with the theme. Run by `pnpm test`,
// before every build.
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { describe, it } from "vitest";
import { absoluteLinks, compareText, corpus, loadCorpus, readIndex, readmeBody } from "./corpus.ts";
import { casePage, chapterPage } from "./render.ts";
import { guide } from "./site.ts";
import { verdict } from "./verdict.ts";
import { onlyKeys, topBlocks, withoutKeys } from "./yamltext.ts";

describe("the corpus", () => {
  const c = corpus();

  it("has every group, in the indexes' order, and every case once", () => {
    assert.equal(c.groups[0]?.name, "examples");
    assert.equal(
      c.cases.size,
      c.groups.map((t) => t.cases.length).reduce((a, b) => a + b, 0),
    );
    assert.deepEqual(
      c.groups.find((t) => t.name === "levels/l0")?.cases.slice(0, 3).map((x) => x.name),
      ["ground", "conv_forward", "max_check"],
    );
  });

  it("gives each test of a valid case a claim at each pinned profile", () => {
    for (const k of c.cases.values()) {
      for (const t of k.tests)
        assert.deepEqual(
          [...t.claims.keys()],
          k.profiles.map((p) => p.label),
          `${k.id}/${t.name}`,
        );
    }
  });

  it("reads a test's claim where it runs", () => {
    const fits = c.cases.get("levels/l1/known_factor")?.tests.find((t) => t.name === "fits");
    assert.deepEqual([...(fits?.claims.keys() ?? [])], ["L1"]);
    assert.deepEqual(fits?.claims.get("L1"), {
      kind: "runs",
      from: "expect",
      outcome: "accepted",
      detail: "witness: {h: 3, w: 4}\nshapes:\n  a: [12, 3]",
    });
  });

  it("writes a page for every case, its label the title", () => {
    for (const k of c.cases.values()) assert.ok(casePage(k).startsWith(`::: v-pre\n\n# ${k.label}\n`), k.id);
  });

  it("reads the site's guide, and writes its chapters", () => {
    const chapters = guide();
    assert.ok(chapters.length > 0);
    for (const ch of chapters) assert.ok(chapterPage(ch, c).includes(`# ${ch.title}`));
  });
});

/** Writes a corpus of the files given, by path, to a new folder, and reads it. */
function corpusOf(files: Record<string, string>) {
  const root = mkdtempSync(join(tmpdir(), "corpus-"));
  try {
    for (const [path, text] of Object.entries(files)) {
      mkdirSync(dirname(join(root, path)), { recursive: true });
      writeFileSync(join(root, path), text);
    }
    return loadCorpus(root);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

describe("a test's claims", () => {
  const c = corpusOf({
    "index.yaml": "title: C\nentries: [t]\n",
    "t/index.yaml": "title: T\nentries: [k]\n",
    "t/README.md": "# T\n\nA topic, [spec](../../spec/x.md).\n",
    "t/k/contract.yaml": "name: k\nlabel: K\ndescription: |\n  K.\nparams: {n: {domain: int}}\n",
    "t/k/instances.yaml": "one: {n: 1}\nzero: {n: 0}\n",
    "t/k/normalized.yaml": "contract: {}\n",
    "t/k/compiled.yaml": [
      "outcome: valid",
      "signature: {params: {}, rules: [], requires: []}",
      "profiles:",
      "  L0:",
      "    determination: {outcome: beyond_profile, needs: {level: L1, extensions: []}}",
      "  L1:",
      "    determination: {outcome: solvable}",
      "    instances: {one: {outcome: instantiated}, zero: {outcome: refused, check: membership, at: $values.n, value: 0}}",
      "  L2:",
      "    determination: {outcome: solvable}",
      "    instances: {one: {outcome: instantiated}, zero: {outcome: instantiated}}",
      "",
    ].join("\n"),
    "t/k/tests/index.yaml": "entries: [b, a]\n",
    "t/k/tests/a.yaml": "name: a\nlabel: A\ninstance: one\ngiven: {x: [1]}\nexpect: {outcome: accepted, witness: {}}\n",
    "t/k/tests/b.yaml": [
      "name: b",
      "label: B",
      "instance: zero",
      "given: {x: [2]}",
      "expect:",
      "  outcome: rejected",
      "  failures: [{check: membership, at: x}]",
      "except:",
      "  L2: {outcome: accepted, witness: {}}",
      "",
    ].join("\n"),
  });
  const k = c.cases.get("t/k");

  it("keeps the tests' order, and the contract less its name, label and description", () => {
    assert.deepEqual(
      k?.tests.map((t) => t.name),
      ["b", "a"],
    );
    assert.equal(k?.contractBody, "params: {n: {domain: int}}");
    assert.equal(k?.tests[0]?.invocation, "instance: zero\ngiven: {x: [2]}");
  });

  it("takes a profile's except over expect, and not_run where the instance isn't instantiated", () => {
    const b = k?.tests[0];
    assert.deepEqual(b?.claims.get("L0"), { kind: "no_run", determination: "needs L1" });
    assert.deepEqual(b?.claims.get("L1"), {
      kind: "not_run",
      instance: "zero",
      instanceOutcome: "refused: membership at $values.n, value 0",
    });
    assert.deepEqual(b?.claims.get("L2"), { kind: "runs", from: "except", outcome: "accepted", detail: "witness: {}" });
    assert.deepEqual(k?.tests[1]?.claims.get("L2"), {
      kind: "runs",
      from: "expect",
      outcome: "accepted",
      detail: "witness: {}",
    });
  });

  it("refuses an index that leaves out a group", () => {
    assert.throws(
      () => corpusOf({ "index.yaml": "title: C\nentries: []\n", "t/index.yaml": "title: T\nentries: []\n" }),
      /index.yaml must name each folder once: t is not named/,
    );
  });

  it("reads nested groups depth first, each with its entries, and its cases those directly in it", () => {
    const k = (name: string) => ({
      [`${name}/contract.yaml`]: `name: ${name.split("/").at(-1)}\nlabel: K\ndescription: K.\n`,
      [`${name}/normalized.yaml`]: "contract: {}\n",
      [`${name}/compiled.yaml`]: "outcome: invalid\nproblems: []\n",
    });
    const nested = corpusOf({
      "index.yaml": "title: C\nentries: [g]\n",
      "g/index.yaml": "title: G\nentries: [h, a]\n",
      "g/h/index.yaml": "title: H\nentries: [b]\n",
      ...k("g/a"),
      ...k("g/h/b"),
    });
    assert.deepEqual(
      nested.groups.map((t) => [t.name, t.title, t.cases.map((x) => x.id)]),
      [
        ["g", "G", ["g/a"]],
        ["g/h", "H", ["g/h/b"]],
      ],
    );
  });

  it("reads a group's title, and its README less its heading, as written", () => {
    const t = c.groups[0];
    assert.equal(t?.title, "T");
    assert.equal(t?.readme, "A topic, [spec](../../spec/x.md).");
    assert.deepEqual(
      c.root.entries.map((e) => (e.kind === "group" ? e.group.name : e.case.id)),
      ["t"],
    );
  });
});

describe("the corpus's index files", () => {
  it("reads an index's title and entries, and refuses one out of form", () => {
    assert.deepEqual(readIndex("title: L0\nentries: [a, b]\n", "index.yaml"), { title: "L0", entries: ["a", "b"] });
    assert.deepEqual(readIndex("entries:\n  - b\n", "tests/index.yaml"), { title: undefined, entries: ["b"] });
    assert.throws(() => readIndex("entries: a\n", "x/index.yaml"), /x\/index\.yaml: entries must be a list/);
  });

  it("reads a README less its heading", () => {
    assert.equal(readmeBody("# L0\n\nWhat L0 pins.\n"), "What L0 pins.");
  });

  it("makes relative links absolute, and leaves the rest", () => {
    assert.equal(
      absoluteLinks("[a](../spec/levels.md#l2) [b](https://x.org/) [c](#here)", "conformance/README.md"),
      "[a](https://github.com/zspacelabs/caliper-contracts/blob/main/spec/levels.md#l2) [b](https://x.org/) [c](#here)",
    );
  });

  it("orders text by code point", () => {
    assert.deepEqual(["b", "a_b", "a", "B", "\u{1F600}", "\uFFFF"].sort(compareText), [
      "B",
      "a",
      "a_b",
      "b",
      "\uFFFF",
      "\u{1F600}",
    ]);
  });
});

describe("a file's top-level keys", () => {
  const text =
    '# a comment\nname: t\nlabel: "T: x"\ndescription: |\n  Two\n\n  lines.\nfor_some:\n  h: {domain: int}\n';

  it("cuts a file at its top-level keys", () => {
    assert.deepEqual(
      topBlocks(text).map((b) => b.key),
      [undefined, "name", "label", "description", "for_some"],
    );
  });

  it("keeps or drops keys as written", () => {
    assert.equal(withoutKeys(text, ["name", "label", "description"]), "for_some:\n  h: {domain: int}");
    assert.equal(onlyKeys(text, ["label", "description"]), 'label: "T: x"\ndescription: |\n  Two\n\n  lines.');
  });
});

describe("a determination's verdict", () => {
  it("says what a profile gives", () => {
    assert.deepEqual(verdict({ outcome: "solvable" }, "L2"), { kind: "ok", text: "solvable at L2" });
    assert.deepEqual(verdict({ outcome: "beyond_profile", needs: { level: "L4", extensions: [] } }, "L3"), {
      kind: "up",
      text: "needs L4",
    });
    assert.deepEqual(verdict({ outcome: "beyond_profile", needs: { level: "L2", extensions: ["latent"] } }, "L2"), {
      kind: "up",
      text: "needs latent",
    });
    assert.deepEqual(verdict({ outcome: "undetermined", free: ["h", "w"] }, "L5"), {
      kind: "no",
      text: "undetermined: h, w free",
    });
  });
});
