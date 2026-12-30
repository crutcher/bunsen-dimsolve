import { defineConfig } from "vitest/config";

// The build-time code's tests: the corpus as the generated pages read it, and the guide's template, checked.
export default defineConfig({
  test: {
    include: [".vitepress/corpus/**/*.test.ts"],
  },
});
