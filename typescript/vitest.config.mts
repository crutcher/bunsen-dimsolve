import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { defineConfig } from "vitest/config";

const root = dirname(fileURLToPath(import.meta.url));

export default defineConfig({
  resolve: {
    // Each @caliper-contracts/* package is tested from its source, without a build.
    alias: [{ find: /^@caliper-contracts\/([a-z-]+)$/, replacement: resolve(root, "packages/$1/src/index.ts") }],
  },
  test: {
    include: ["packages/*/src/**/*.test.ts"],
  },
});
