import { strict as assert } from "node:assert";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { describe, it } from "vitest";
import { type Corpus, type CorpusGroup, loadCorpus } from "./corpus.ts";
import { casePage, groupPage, readmeOnSite } from "./render.ts";

/** Writes a corpus of the files given, by path, to a new folder, and reads it. */
function corpusOf(files: Record<string, string>): Corpus {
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

/** An invalid case's files: enough for a page. */
function aCase(path: string, label: string): Record<string, string> {
  return {
    [`${path}/contract.yaml`]: `name: ${path.split("/").at(-1)}\nlabel: ${label}\ndescription: About ${label}.\n`,
    [`${path}/normalized.yaml`]: "contract: {}\n",
    [`${path}/compiled.yaml`]: "outcome: invalid\nproblems: []\n",
  };
}

function corpusWith(readme: string): { corpus: Corpus; g: CorpusGroup } {
  const corpus = corpusOf({
    "index.yaml": "title: The corpus\nentries: [g]\n",
    "g/index.yaml": "title: G\nentries: [a, b, h]\n",
    "g/README.md": `# G\n\n${readme}`,
    "g/h/index.yaml": "title: H\nentries: [c]\n",
    ...aCase("g/a", "Case A"),
    ...aCase("g/b", "Case B"),
    ...aCase("g/h/c", "Case C"),
  });
  return { corpus, g: corpus.groups[0] as CorpusGroup };
}

describe("a group's README on the site", () => {
  it("shows an embedded case whole, under its label, and lists the cases it doesn't embed after the groups", () => {
    const { corpus, g } = corpusWith('Before.\n\n[The first](a/ "embed")\n\nAfter.\n');
    const { embedded } = readmeOnSite(g, corpus);
    assert.deepEqual([...embedded], ["g/a"]);
    const p = groupPage(g, corpus);
    assert.match(p, /^# G$/m);
    assert.match(p, /### \[The first\]\(\/reference\/corpus\/g\/a\)\n\nAbout Case A\./);
    assert.match(p, /\[Open it in the playground\]\(\/playground\/\?case=g%2Fa\)/);
    assert.ok(p.indexOf("Before.") < p.indexOf("### [The first]") && p.indexOf("### [The first]") < p.indexOf("After."));
    assert.match(p, /## Groups\n\n- \[H\]\(\/reference\/corpus\/g\/h\)\n\n## Other cases\n\n- \[`b`\]\(\/reference\/corpus\/g\/b\): Case B/);
    assert.doesNotMatch(p.slice(p.indexOf("## Other cases")), /`a`/);
  });

  it("gives an embed with no label its case's label", () => {
    const { corpus, g } = corpusWith('[](h/c/ "embed")\n');
    assert.match(readmeOnSite(g, corpus).markdown, /^### \[Case C\]\(\/reference\/corpus\/g\/h\/c\)/);
  });

  it("links a case or a group it names to its page, and any other file to GitHub", () => {
    const { corpus, g } = corpusWith(
      "[a](a/), [h](h), [up](../), [spec](../../spec/levels.md#l2), [file](a/contract.yaml), [web](https://x.org/), [here](#here)\n",
    );
    assert.equal(
      readmeOnSite(g, corpus).markdown,
      "[a](/reference/corpus/g/a), [h](/reference/corpus/g/h), [up](/reference/corpus/), " +
        "[spec](https://github.com/zspacelabs/caliper-contracts/blob/main/spec/levels.md#l2), " +
        "[file](https://github.com/zspacelabs/caliper-contracts/blob/main/conformance/g/a/contract.yaml), " +
        "[web](https://x.org/), [here](#here)",
    );
  });

  it("refuses an embed that names no case, or that shares its line", () => {
    assert.throws(() => groupPage(corpusWith('[h](h/ "embed")\n').g, corpusWith("").corpus), /names no case/);
    const missing = corpusWith('[z](z/ "embed")\n');
    assert.throws(() => groupPage(missing.g, missing.corpus), /conformance\/g\/README\.md: the embed z\/ names no case/);
    const inline = corpusWith('See [a](a/ "embed") here.\n');
    assert.throws(() => groupPage(inline.g, inline.corpus), /alone on its line/);
  });

  it("leaves code as written: a code span, and a fenced block", () => {
    const { corpus, g } = corpusWith('Write `[label](case/ "embed")` alone, as [a](a/).\n\n```md\n[x](a/ "embed")\n```\n');
    assert.equal(
      readmeOnSite(g, corpus).markdown,
      'Write `[label](case/ "embed")` alone, as [a](/reference/corpus/g/a).\n\n```md\n[x](a/ "embed")\n```',
    );
  });

  it("lists a group's cases where it has no README", () => {
    const { corpus } = corpusWith("");
    const h = corpus.groups[1] as CorpusGroup;
    assert.match(groupPage(h, corpus), /## Cases\n\n- \[`c`\]\(\/reference\/corpus\/g\/h\/c\): Case C/);
  });
});

describe("a case's page", () => {
  it("names its group, and opens it in the playground", () => {
    const { corpus } = corpusWith("");
    const p = casePage(corpus.cases.get("g/h/c") as NonNullable<ReturnType<typeof corpus.cases.get>>);
    assert.match(p, /in \[`g\/h`\]\(\/reference\/corpus\/g\/h\)\. \[Open it in the playground\]\(\/playground\/\?case=g%2Fh%2Fc\)/);
  });
});
