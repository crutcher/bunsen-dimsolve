import { fileURLToPath } from "node:url";
import { type DefaultTheme, defineConfig } from "vitepress";
import { REPO as repo } from "./corpus/corpus.ts";
import { corpusSidebar, guideSidebar } from "./corpus/site.ts";

/** The site's own pages, and the guide's chapters, generated from guide.yaml. */
const sidebar: DefaultTheme.SidebarItem[] = [
  {
    text: "Getting started",
    items: [{ text: "What caliper-contracts does", link: "/getting-started/" }],
  },
  {
    text: "Concepts",
    items: [{ text: "Stages and outcomes", link: "/concepts/" }],
  },
  guideSidebar(),
  {
    text: "Writing contracts",
    items: [
      { text: "Which contracts solve", link: "/writing-contracts/" },
      { text: "L0: read and check", link: "/writing-contracts/l0" },
      { text: "L1: one at a time", link: "/writing-contracts/l1" },
      { text: "L2: linear systems", link: "/writing-contracts/l2" },
      { text: "L3: division with remainder", link: "/writing-contracts/l3" },
      { text: "L4: cases", link: "/writing-contracts/l4" },
      { text: "L5: roots and logs", link: "/writing-contracts/l5" },
      { text: "What no level solves", link: "/writing-contracts/no-level" },
      { text: "Extensions", link: "/writing-contracts/extensions" },
      { text: "Costs and habits", link: "/writing-contracts/costs" },
    ],
  },
  {
    text: "Playground",
    items: [{ text: "Any case, solved live", link: "/playground/" }],
  },
  {
    text: "Reference",
    items: [
      { text: "The specification", link: "/reference/" },
      { text: "The conformance corpus", link: "/reference/corpus/" },
    ],
  },
  {
    text: "Implementations",
    items: [{ text: "Profiles and checks", link: "/implementations/" }],
  },
];

export default defineConfig({
  title: "caliper-contracts",
  description:
    "The satisfier for shape contracts' dimension expressions: a spec, a conformance suite and three implementations.",
  // Served by GitHub Pages under the repository's name: zspacelabs.ai/caliper-contracts/.
  base: "/caliper-contracts/",
  cleanUrls: true,
  lastUpdated: false,
  themeConfig: {
    nav: [
      { text: "Guide", link: "/guide/" },
      { text: "Writing contracts", link: "/writing-contracts/" },
      { text: "Corpus", link: "/reference/corpus/" },
      { text: "Playground", link: "/playground/" },
      { text: "Spec", link: `${repo}/tree/main/spec` },
    ],
    sidebar: {
      // Every topic and case of the corpus, generated from conformance/.
      "/reference/corpus/": corpusSidebar(),
      "/": sidebar,
    },
    socialLinks: [{ icon: "github", link: repo }],
    search: { provider: "local" },
  },
  vite: {
    // The examples are the corpus's cases, outside the docs root.
    server: { fs: { allow: [".."] } },
    resolve: {
      // The live demos run the TypeScript trial's core, from its source; the examples' folders are read by the
      // TypeScript CLI's corpus layout, which needs only the core, and no Node APIs.
      alias: {
        "@caliper-contracts/core": fileURLToPath(
          new URL("../../typescript/packages/core/src/index.ts", import.meta.url),
        ),
        "@caliper-contracts/layout": fileURLToPath(
          new URL("../../typescript/packages/cli/src/layout.ts", import.meta.url),
        ),
      },
      // The core's one dependency, from the docs' own install.
      dedupe: ["yaml"],
    },
  },
});
