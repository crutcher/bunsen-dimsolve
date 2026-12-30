/**
 * The user guide's template, `docs/guide.yaml`: a list of chapters, each `{id, title, intro?, cases}`, where each
 * entry of `cases` is a case's id, `<topic>/<name>`, for the whole case, or `{case, tests?, at?}`, for a selection of
 * its tests, shown at one of its pinned profiles. The build writes a page for each chapter, in order (render.ts).
 *
 * {@link readGuide} reads the template and checks it against the corpus: a chapter, a case, a test or a profile that
 * isn't there is a {@link GuideError}, which fails the build with every problem, each naming what it refers to.
 *
 * @module
 */
import { parseDocument } from "yaml";

/** A case shown in a chapter: the case, and the tests and the profile it is shown with. */
export interface GuideEntry {
  /** The case's id, `<topic>/<name>`. */
  readonly case: string;
  /** The tests shown, by name, in this order; `undefined` for every test, in the case's order. */
  readonly tests: readonly string[] | undefined;
  /** The one pinned profile shown, by label; `undefined` for every pinned profile. */
  readonly at: string | undefined;
}

/** A chapter of the guide: a page. */
export interface GuideChapter {
  /** Its id: its page's name, `guide/<id>`. */
  readonly id: string;
  /** Its title. */
  readonly title: string;
  /** Its introduction, Markdown, where it has one. */
  readonly intro: string | undefined;
  /** The cases it shows, in order. */
  readonly cases: readonly GuideEntry[];
}

/** What the guide may refer to in a case: its tests' names and its pinned profiles' labels. */
export interface CaseRefs {
  readonly tests: readonly string[];
  readonly profiles: readonly string[];
}

/** A guide that refers to what isn't there, or isn't in the template's shape: every problem, a line each. */
export class GuideError extends Error {
  readonly problems: readonly string[];
  constructor(file: string, problems: readonly string[]) {
    super(
      `${file}: ${problems.length} problem${problems.length === 1 ? "" : "s"}:\n${problems.map((p) => `  - ${p}`).join("\n")}`,
    );
    this.name = "GuideError";
    this.problems = problems;
  }
}

const ID = /^[a-z0-9][a-z0-9_-]*$/;

function isRecord(v: unknown): v is Record<string, unknown> {
  return typeof v === "object" && v !== null && !Array.isArray(v);
}

function unknownKeys(v: Record<string, unknown>, allowed: readonly string[], where: string, problems: string[]): void {
  for (const k of Object.keys(v)) {
    if (!allowed.includes(k)) problems.push(`${where}: unknown key \`${k}\` (allowed: ${allowed.join(", ")})`);
  }
}

function readEntry(
  raw: unknown,
  where: string,
  lookup: (id: string) => CaseRefs | undefined,
  problems: string[],
): GuideEntry | undefined {
  let id: unknown;
  let tests: unknown;
  let at: unknown;
  if (typeof raw === "string") id = raw;
  else if (isRecord(raw)) {
    unknownKeys(raw, ["case", "tests", "at"], where, problems);
    ({ case: id, tests, at } = raw);
  } else {
    problems.push(`${where}: a case is a case's id or {case, tests, at}`);
    return undefined;
  }
  if (typeof id !== "string") {
    problems.push(`${where}: \`case\` is a case's id, <topic>/<name>`);
    return undefined;
  }
  const refs = lookup(id);
  if (refs === undefined) {
    problems.push(`${where}: no case \`${id}\` in the corpus`);
    return undefined;
  }
  if (tests !== undefined && (!Array.isArray(tests) || !tests.every((t) => typeof t === "string"))) {
    problems.push(`${where}: \`tests\` of \`${id}\` is a list of test names`);
    tests = undefined;
  }
  for (const t of (tests as string[] | undefined) ?? []) {
    if (!refs.tests.includes(t)) {
      const has = refs.tests.length === 0 ? "it has none" : `it has ${refs.tests.join(", ")}`;
      problems.push(`${where}: no test \`${t}\` in \`${id}\` (${has})`);
    }
  }
  if (at !== undefined && typeof at !== "string") {
    problems.push(`${where}: \`at\` of \`${id}\` is a profile's label, such as L2 or L5-latent`);
    at = undefined;
  }
  if (typeof at === "string" && !refs.profiles.includes(at)) {
    const pinned = refs.profiles.length === 0 ? "it is pinned at none" : `it is pinned at ${refs.profiles.join(", ")}`;
    problems.push(`${where}: \`${id}\` is not pinned at profile \`${at}\` (${pinned})`);
  }
  return { case: id, tests: tests as string[] | undefined, at: at as string | undefined };
}

/**
 * Reads the guide's template, and checks it against the corpus, whose cases `lookup` gives by id: its chapters, in
 * order, or a {@link GuideError} with each problem. A chapter's `id` is a name for its page, lowercase, unique, and
 * not `index`; each case it names is in the corpus, each test it names is that case's, and the profile it names is
 * one the case is pinned at.
 *
 * @example
 * ```ts
 * readGuide("- {id: first, title: First, cases: [levels/l0/conv_forward]}", () => ({ tests: ["fits"], profiles: ["L0"] }));
 * // [{ id: "first", title: "First", intro: undefined, cases: [{ case: "levels/l0/conv_forward", tests: undefined, at: undefined }] }]
 * readGuide("- {id: first, title: First, cases: [docs/nope]}", () => undefined);
 * // throws GuideError: guide.yaml: 1 problem: chapter `first`, case 1: no case `docs/nope` in the corpus
 * ```
 */
export function readGuide(
  text: string,
  lookup: (id: string) => CaseRefs | undefined,
  file = "guide.yaml",
): GuideChapter[] {
  const doc = parseDocument(text, { version: "1.2", uniqueKeys: true });
  if (doc.errors.length > 0)
    throw new GuideError(
      file,
      doc.errors.map((e) => e.message),
    );
  const raw: unknown = doc.toJS();
  if (!Array.isArray(raw)) throw new GuideError(file, ["the guide is a list of chapters"]);
  const problems: string[] = [];
  const ids = new Set<string>();
  const chapters: GuideChapter[] = [];
  for (const [i, ch] of raw.entries()) {
    const at = `chapter ${i + 1}`;
    if (!isRecord(ch)) {
      problems.push(`${at}: a chapter is {id, title, intro, cases}`);
      continue;
    }
    unknownKeys(ch, ["id", "title", "intro", "cases"], at, problems);
    const { id, title, intro, cases } = ch;
    if (typeof id !== "string" || !ID.test(id) || id === "index") {
      problems.push(`${at}: \`id\` is a page's name, of a-z, 0-9, _ and -, and not index`);
      continue;
    }
    const where = `chapter \`${id}\``;
    if (ids.has(id)) problems.push(`${where}: the id is another chapter's`);
    ids.add(id);
    if (typeof title !== "string" || title.trim() === "") problems.push(`${where}: \`title\` is a line of text`);
    if (intro !== undefined && typeof intro !== "string") problems.push(`${where}: \`intro\` is Markdown text`);
    if (!Array.isArray(cases)) {
      problems.push(`${where}: \`cases\` is a list`);
      continue;
    }
    const entries = cases.flatMap((c, j) => readEntry(c, `${where}, case ${j + 1}`, lookup, problems) ?? []);
    chapters.push({
      id,
      title: String(title),
      intro: typeof intro === "string" ? intro : undefined,
      cases: entries,
    });
  }
  if (problems.length > 0) throw new GuideError(file, problems);
  return chapters;
}
