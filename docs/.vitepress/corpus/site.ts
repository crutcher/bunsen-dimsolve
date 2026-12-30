/**
 * What the site's config and its dynamic routes read from the corpus: each generated page's route and Markdown, and
 * the sidebar over them.
 *
 * @module
 */
import type { DefaultTheme } from "vitepress";
import { type CorpusGroup, corpus } from "./corpus.ts";
import { CORPUS_BASE, casePage, casePath, groupPage, groupPath } from "./render.ts";

/** A generated page: its route's parameters, and its Markdown. */
export interface GeneratedPage<P extends Record<string, string>> {
  readonly params: P;
  readonly content: string;
}

/** `reference/corpus/[page].md`: the corpus's own group's page, as `index`, and each group's, by its path. */
export function corpusIndexPages(): GeneratedPage<{ page: string }>[] {
  const c = corpus();
  return [
    { params: { page: "index" }, content: groupPage(c.root, c) },
    ...c.groups.map((g) => {
      if (g.name === "index")
        throw new Error("conformance/index/: a group can't be named index, the corpus's own page");
      return { params: { page: g.name }, content: groupPage(g, c) };
    }),
  ];
}

/** `reference/corpus/[topic]/[case].md`: a page per case, `topic` the path of its group. */
export function casePages(): GeneratedPage<{ topic: string; case: string }>[] {
  return [...corpus().cases.values()].map((c) => ({ params: { topic: c.group, case: c.name }, content: casePage(c) }));
}

/** A group in the sidebar: its title, then its entries, in order, folded. */
function groupItem(g: CorpusGroup): DefaultTheme.SidebarItem {
  return {
    text: g.title,
    link: groupPath(g.name),
    collapsed: true,
    items: g.entries.map((e) =>
      e.kind === "group" ? groupItem(e.group) : { text: e.case.name, link: casePath(e.case.id) },
    ),
  };
}

/** The sidebar under `reference/corpus/`: the corpus's groups, each with its entries, folded. */
export function corpusSidebar(): DefaultTheme.SidebarItem[] {
  const c = corpus();
  return [
    { text: "The site", link: "/" },
    { text: c.root.title, link: CORPUS_BASE },
    ...c.root.entries.flatMap((e) => (e.kind === "group" ? [groupItem(e.group)] : [])),
  ];
}
