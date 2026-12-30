/**
 * The generated pages' Markdown, from the corpus (corpus.ts) and the guide's template (guide.ts): a page per case,
 * an index per topic, one over every topic, and a page per chapter of the guide, with the guide's contents. The
 * dynamic routes under `reference/corpus/` and `guide/` give it to VitePress, which renders it as any page.
 *
 * Each page's body is in a `v-pre` container, so that no text of the corpus is read as a Vue template.
 *
 * @module
 */
import { type Claim, type Corpus, type CorpusCase, type CorpusTest, type CorpusTopic, REPO } from "./corpus.ts";
import type { GuideChapter, GuideEntry } from "./guide.ts";

/** Where the corpus's pages are, under the site's base. */
export const CORPUS_BASE = "/reference/corpus/";
/** Where the guide's pages are, under the site's base. */
export const GUIDE_BASE = "/guide/";

/** A case's page. */
export const casePath = (id: string): string => `${CORPUS_BASE}${id}`;
/** A topic's index page. */
export const topicPath = (topic: string): string => `${CORPUS_BASE}${topic}`;
/** A chapter's page. */
export const chapterPath = (id: string): string => `${GUIDE_BASE}${id}`;

/** A fenced code block, its fence longer than any run of backticks in the text. */
function fence(text: string, lang: string, indent = ""): string {
  const longest = Math.max(2, ...[...text.matchAll(/`+/g)].map((m) => m[0].length));
  const f = "`".repeat(longest + 1);
  return [`${f}${lang}`, ...text.split("\n"), f].map((l) => (l === "" ? l : indent + l)).join("\n");
}

/** Inline code, its backticks longer than any run in the text. */
function code(text: string): string {
  const longest = Math.max(0, ...[...text.matchAll(/`+/g)].map((m) => m[0].length));
  const f = "`".repeat(longest + 1);
  return longest === 0 ? `${f}${text}${f}` : `${f} ${text} ${f}`;
}

function page(body: string[]): string {
  return ["::: v-pre", ...body, ":::", ""].join("\n\n");
}

function claimWords(claim: Claim): string {
  switch (claim.kind) {
    case "runs":
      return claim.outcome;
    case "not_run":
      return `not run: its instance ${code(claim.instance)} is ${claim.instanceOutcome}`;
    case "no_run":
      return `doesn't run there: ${claim.determination}`;
  }
}

/** A test's claims at the profiles shown, a line each, with consecutive profiles that claim the same merged. */
function claimLines(t: CorpusTest, at: string | undefined): string[] {
  const groups: { labels: string[]; claim: Claim; key: string }[] = [];
  for (const [label, claim] of t.claims) {
    if (at !== undefined && label !== at) continue;
    const key = JSON.stringify(claim);
    const last = groups[groups.length - 1];
    if (last !== undefined && last.key === key) last.labels.push(label);
    else groups.push({ labels: [label], claim, key });
  }
  return groups.map(({ labels, claim }) => {
    const from = claim.kind === "runs" && claim.from === "except" ? ` (its ${code("except")})` : "";
    const head = `- **${labels.join(", ")}**${from}: ${claimWords(claim)}`;
    return claim.kind === "runs" && claim.detail !== "" ? `${head}\n\n${fence(claim.detail, "yaml", "  ")}` : head;
  });
}

function renderTest(t: CorpusTest, c: CorpusCase, at: string | undefined, heading: string): string[] {
  const out = [`${heading} ${code(t.name)}${t.label === t.name ? "" : `: ${t.label}`}`];
  if (t.description !== undefined) out.push(t.description.trim());
  out.push(t.invocation === "" ? "No instance and no given shapes." : fence(t.invocation, "yaml"));
  if (c.outcome === "invalid") out.push("The case is invalid, so the test runs at no profile.");
  else out.push(claimLines(t, at).join("\n"));
  return out;
}

/** What a case is pinned at, in words: `L3: needs L4 · L4: solvable at L4`. */
function verdicts(c: CorpusCase, at: string | undefined): string {
  if (c.outcome === "invalid") return "**Invalid**: pinned at no profile.";
  const shown = c.profiles.filter((p) => at === undefined || p.label === at);
  return `**Pinned at** ${shown.map((p) => `${p.label}: ${p.verdict}`).join(" · ")}`;
}

interface CaseView {
  /** The tests shown, by name, in this order; all of them, in the case's order, where `undefined`. */
  readonly tests: readonly string[] | undefined;
  /** The one profile shown; all of them where `undefined`. */
  readonly at: string | undefined;
}

/** The case's contract, instances and tests, with sections at `level`, or as labelled paragraphs where it is 0. */
function caseParts(c: CorpusCase, view: CaseView, level: number): string[] {
  const section = (title: string) => (level === 0 ? `**${title}**` : `${"#".repeat(level)} ${title}`);
  const testHeading = level === 0 ? "###" : "#".repeat(level + 1);
  const out: string[] = [];
  if (c.description !== undefined) out.push(c.description.trim());
  out.push(verdicts(c, view.at));
  out.push(section("Contract"), fence(c.contractBody, "yaml"));
  if (c.instances !== undefined) out.push(section("Instances"), fence(c.instances, "yaml"));
  const tests = view.tests === undefined ? c.tests : view.tests.flatMap((n) => c.tests.find((t) => t.name === n) ?? []);
  if (tests.length > 0) {
    out.push(section("Tests"));
    for (const t of tests) out.push(...renderTest(t, c, view.at, testHeading));
  }
  return out;
}

/**
 * A case's page: its label as the title, its description, the contract, its instances, each test in its order with
 * its claim at each pinned profile, and what `compiled.yaml` gives: the signature or the problems, and each pinned
 * profile's determination and instances.
 */
export function casePage(c: CorpusCase): string {
  const folder = `${REPO}/tree/main/conformance/${c.id}`;
  const out = [
    `# ${c.label}`,
    `Case [${code(c.id)}](${folder}), in topic [${code(c.topic)}](${topicPath(c.topic)}).`,
    ...caseParts(c, { tests: undefined, at: undefined }, 2),
    "## Compiled",
  ];
  if (c.problems !== undefined) out.push("The case is invalid. Its problems:", fence(c.problems, "yaml"));
  if (c.signature !== undefined) out.push("The signature:", fence(c.signature, "yaml"));
  if (c.profiles.length > 0) {
    const named = c.profiles.some((p) => p.instances.size > 0);
    const rows = c.profiles.map((p) => {
      const inst = [...p.instances].map(([n, o]) => `${code(n)}: ${o}`).join("; ");
      return `| ${p.label} | ${p.verdict} |${named ? ` ${inst} |` : ""}`;
    });
    out.push(
      [`| Profile | Determination |${named ? " Instances |" : ""}`, `|----|----|${named ? "----|" : ""}`, ...rows].join(
        "\n",
      ),
    );
  }
  return page(out);
}

/** A topic's index: what it pins, and its cases in its `INDEX.md` order. */
export function topicPage(t: CorpusTopic): string {
  return page([
    `# Topic ${code(t.name)}`,
    t.about,
    t.cases.map((c, i) => `${i + 1}. [${code(c.name)}](${casePath(c.id)}): ${c.label}`).join("\n"),
    `[All topics](${CORPUS_BASE})`,
  ]);
}

/** The index over every topic, in the order of the README's topic table. */
export function corpusPage(corpus: Corpus): string {
  return page([
    "# The conformance corpus",
    `Every case of the [conformance corpus](${REPO}/blob/main/conformance/README.md), a page each: its contract, its ` +
      "tests, and what each pinned profile gives. These are the results every implementation is tested against. " +
      "The topics are in the order of the corpus's README.",
    ...corpus.topics.flatMap((t) => [
      `## [${code(t.name)}](${topicPath(t.name)})`,
      `${t.about}\n\n${t.cases.length} case${t.cases.length === 1 ? "" : "s"}.`,
    ]),
  ]);
}

function entryPage(e: GuideEntry, corpus: Corpus): string[] {
  const c = corpus.cases.get(e.case) as CorpusCase;
  const at = e.at === undefined ? "" : `, at ${e.at}`;
  const some =
    e.tests === undefined || e.tests.length === c.tests.length
      ? ""
      : `, ${e.tests.length} of its ${c.tests.length} tests`;
  const from = `From the case [${code(c.id)}](${casePath(c.id)})${at}${some}.`;
  return [`## ${c.label}`, from, ...caseParts(c, { tests: e.tests, at: e.at }, 0)];
}

/** A chapter of the guide: its title, its introduction, and each case it shows, with the tests it selects. */
export function chapterPage(ch: GuideChapter, corpus: Corpus): string {
  return page([
    `# ${ch.title}`,
    ...(ch.intro === undefined ? [] : [ch.intro.trim()]),
    ...ch.cases.flatMap((e) => entryPage(e, corpus)),
  ]);
}

/** The guide's contents: its chapters, in order. */
export function guidePage(chapters: readonly GuideChapter[]): string {
  return page([
    "# The guide",
    "The guide's chapters, each a page of cases from the corpus, with the tests that show the point.",
    chapters.map((ch, i) => `${i + 1}. [${ch.title}](${chapterPath(ch.id)})`).join("\n"),
  ]);
}
