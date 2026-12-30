/**
 * The generated pages' Markdown, from the corpus (corpus.ts) and the guide's template (guide.ts): a page per case,
 * a page per group, which shows its README with the cases it embeds, then its other entries, and a page per chapter
 * of the guide, with the guide's contents. The dynamic routes under `reference/corpus/` and `guide/` give it to
 * VitePress, which renders it as any page.
 *
 * Each page's body is in a `v-pre` container, so that no text of the corpus is read as a Vue template.
 *
 * @module
 */
import { type Claim, type Corpus, type CorpusCase, type CorpusGroup, type CorpusTest, REPO } from "./corpus.ts";
import type { GuideChapter, GuideEntry } from "./guide.ts";

/** Where the corpus's pages are, under the site's base. */
export const CORPUS_BASE = "/reference/corpus/";
/** Where the guide's pages are, under the site's base. */
export const GUIDE_BASE = "/guide/";

/** A case's page. */
export const casePath = (id: string): string => `${CORPUS_BASE}${id}`;
/** A group's page, by its path; the corpus's own, for `""`. */
export const groupPath = (name: string): string => `${CORPUS_BASE}${name}`;
/** The playground, with a case chosen. */
export const PLAYGROUND = "/playground/";
/** The playground, with the case `id` loaded. */
export const playgroundPath = (id: string): string => `${PLAYGROUND}?case=${encodeURIComponent(id)}`;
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
    `Case [${code(c.id)}](${folder}), in [${code(c.group)}](${groupPath(c.group)}). ` +
      `[Open it in the playground](${playgroundPath(c.id)}).`,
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

/** A link of a README, as the site gives it. */
type Target = { kind: "case"; case: CorpusCase } | { kind: "group"; group: CorpusGroup } | { kind: "file"; url: string };

/**
 * Where a relative link in the README of the group `from` leads: the page of a case or a group it names, or else
 * the file on GitHub.
 */
function linkTarget(target: string, from: string, corpus: Corpus): Target {
  const base = `file:///conformance/${from === "" ? "" : `${from}/`}`;
  const url = new URL(target, base);
  const inCorpus = url.pathname.startsWith("/conformance/") ? url.pathname.slice("/conformance/".length) : undefined;
  if (inCorpus !== undefined && url.hash === "") {
    const path = inCorpus.replace(/\/$/, "");
    const c = corpus.cases.get(path);
    if (c !== undefined) return { kind: "case", case: c };
    const g = path === "" ? corpus.root : corpus.groups.find((x) => x.name === path);
    if (g !== undefined) return { kind: "group", group: g };
  }
  const blob = new URL(target, `${REPO}/blob/main/conformance/${from === "" ? "" : `${from}/`}`);
  return { kind: "file", url: blob.href };
}

/** An embed: a line that is a link alone, titled `embed`: `[label](case/ "embed")`. */
const EMBED = /^\[([^\]]*)\]\(([^)\s]+) "embed"\)$/;

/**
 * A group's README, as its page shows it: each embed replaced by its case, shown whole, and each other relative
 * link made a link to the page of the case or group it names, or else to the file on GitHub. Throws, naming the
 * README, where an embed names no case, or isn't alone on its line. Gives the cases it embeds, too.
 */
export function readmeOnSite(g: CorpusGroup, corpus: Corpus): { markdown: string; embedded: Set<string> } {
  const where = ["conformance", ...(g.name === "" ? [] : [g.name]), "README.md"].join("/");
  const embedded = new Set<string>();
  const lines = (g.readme ?? "").split("\n").map((line) => {
    const m = EMBED.exec(line.trim());
    if (m === null) {
      if (/\]\([^)\s]+ "embed"\)/.test(line)) throw new Error(`${where}: an embed must be alone on its line: ${line}`);
      return line.replace(/\]\(([^)\s]+)(\s+"[^"]*")?\)/g, (whole, t: string, title: string | undefined) => {
        if (/^([a-z]+:|#|\/)/i.test(t)) return whole;
        const to = linkTarget(t, g.name, corpus);
        const href = to.kind === "case" ? casePath(to.case.id) : to.kind === "group" ? groupPath(to.group.name) : to.url;
        return `](${href}${title ?? ""})`;
      });
    }
    const to = linkTarget(m[2] as string, g.name, corpus);
    if (to.kind !== "case") throw new Error(`${where}: the embed ${m[2]} names no case`);
    embedded.add(to.case.id);
    return [
      `### [${m[1] === "" ? to.case.label : m[1]}](${casePath(to.case.id)})`,
      ...caseParts(to.case, { tests: undefined, at: undefined }, 0),
      `[Open it in the playground](${playgroundPath(to.case.id)}).`,
    ].join("\n\n");
  });
  return { markdown: lines.join("\n"), embedded };
}

/**
 * A group's page: its title, its README with the cases it embeds, then the groups in it, and its cases that the
 * README doesn't embed, each in its `index.yaml`'s order.
 */
export function groupPage(g: CorpusGroup, corpus: Corpus): string {
  const { markdown, embedded } = readmeOnSite(g, corpus);
  const groups = g.entries.flatMap((e) => (e.kind === "group" ? [e.group] : []));
  const rest = g.cases.filter((c) => !embedded.has(c.id));
  const out = [`# ${g.title}`];
  if (markdown.trim() !== "") out.push(markdown.trim());
  if (groups.length > 0)
    out.push("## Groups", groups.map((x) => `- [${x.title}](${groupPath(x.name)})`).join("\n"));
  if (rest.length > 0)
    out.push(
      embedded.size > 0 ? "## Other cases" : "## Cases",
      rest.map((c) => `- [${code(c.name)}](${casePath(c.id)}): ${c.label}`).join("\n"),
    );
  return page(out);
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
