import { fileURLToPath } from "node:url";
import { defineConfig } from "vitepress";

const repo = "https://github.com/crutcher/bunsen-dimsolve";

export default defineConfig({
  title: "caliper-contracts",
  description:
    "The satisfier for shape contracts' dimension expressions: a spec, a conformance suite and three implementations.",
  // Served by GitHub Pages under the repository's name: zspacelabs.ai/bunsen-dimsolve/.
  base: "/bunsen-dimsolve/",
  cleanUrls: true,
  lastUpdated: false,
  themeConfig: {
    nav: [
      { text: "Writing contracts", link: "/writing-contracts/" },
      { text: "Spec", link: `${repo}/tree/main/spec` },
    ],
    sidebar: [
      {
        text: "Getting started",
        items: [{ text: "What caliper-contracts does", link: "/getting-started/" }],
      },
      {
        text: "Concepts",
        items: [{ text: "Stages and outcomes", link: "/concepts/" }],
      },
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
        text: "Reference",
        items: [{ text: "The specification", link: "/reference/" }],
      },
      {
        text: "Implementations",
        items: [{ text: "Profiles and checks", link: "/implementations/" }],
      },
    ],
    socialLinks: [{ icon: "github", link: repo }],
    search: { provider: "local" },
  },
  vite: {
    // The examples are the corpus's docs cases, outside the docs root.
    server: { fs: { allow: [".."] } },
    resolve: {
      // The live demos run the TypeScript trial's core, from its source.
      alias: { "@caliper-contracts/core": fileURLToPath(new URL("../../typescript/packages/core/src/index.ts", import.meta.url)) },
      // The core's one dependency, from the docs' own install.
      dedupe: ["yaml"],
    },
  },
});
