/**
 * What the site's config and its dynamic routes read from the corpus and the guide: the guide's chapters, checked
 * against the corpus, each generated page's route and Markdown, and the sidebars over them.
 *
 * @module
 */
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import type { DefaultTheme } from "vitepress";
import { corpus } from "./corpus.ts";
import { type GuideChapter, readGuide } from "./guide.ts";
import {
  CORPUS_BASE,
  casePage,
  casePath,
  chapterPage,
  chapterPath,
  corpusPage,
  GUIDE_BASE,
  guidePage,
  topicPage,
  topicPath,
} from "./render.ts";

/** The guide's template, `docs/guide.yaml`. */
export const GUIDE_FILE = fileURLToPath(new URL("../../guide.yaml", import.meta.url));

let cachedGuide: GuideChapter[] | undefined;

/** The guide's chapters, checked against the corpus: a reference to what isn't there throws, naming it. */
export function guide(): GuideChapter[] {
  const cases = corpus().cases;
  cachedGuide ??= readGuide(
    readFileSync(GUIDE_FILE, "utf8"),
    (id) => {
      const c = cases.get(id);
      return c === undefined
        ? undefined
        : { tests: c.tests.map((t) => t.name), profiles: c.profiles.map((p) => p.label) };
    },
    "docs/guide.yaml",
  );
  return cachedGuide;
}

/** A generated page: its route's parameters, and its Markdown. */
export interface GeneratedPage<P extends Record<string, string>> {
  readonly params: P;
  readonly content: string;
}

/** `reference/corpus/[page].md`: the index over every topic, as `index`, and each topic's index. */
export function corpusIndexPages(): GeneratedPage<{ page: string }>[] {
  const c = corpus();
  return [
    { params: { page: "index" }, content: corpusPage(c) },
    ...c.topics.map((t) => {
      if (t.name === "index")
        throw new Error("conformance/index/: a topic can't be named index, the corpus's own page");
      return { params: { page: t.name }, content: topicPage(t) };
    }),
  ];
}

/** `reference/corpus/[topic]/[case].md`: a page per case. */
export function casePages(): GeneratedPage<{ topic: string; case: string }>[] {
  return [...corpus().cases.values()].map((c) => ({ params: { topic: c.topic, case: c.name }, content: casePage(c) }));
}

/** `guide/[page].md`: the guide's contents, as `index`, and a page per chapter. */
export function guidePages(): GeneratedPage<{ page: string }>[] {
  const chapters = guide();
  return [
    { params: { page: "index" }, content: guidePage(chapters) },
    ...chapters.map((ch) => ({ params: { page: ch.id }, content: chapterPage(ch, corpus()) })),
  ];
}

/** The sidebar under `reference/corpus/`: every topic, each with its cases, folded. */
export function corpusSidebar(): DefaultTheme.SidebarItem[] {
  return [
    { text: "The site", link: "/" },
    { text: "The corpus", link: CORPUS_BASE },
    ...corpus().topics.map((t) => ({
      text: t.name,
      link: topicPath(t.name),
      collapsed: true,
      items: t.cases.map((c) => ({ text: c.name, link: casePath(c.id) })),
    })),
  ];
}

/** The guide's group of the sidebar: its contents, then each chapter. */
export function guideSidebar(): DefaultTheme.SidebarItem {
  return {
    text: "Guide",
    link: GUIDE_BASE,
    items: guide().map((ch) => ({ text: ch.title, link: chapterPath(ch.id) })),
  };
}
