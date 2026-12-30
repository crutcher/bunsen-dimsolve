<script setup lang="ts">
// One docs case from the conformance corpus, conformance/docs/<case>/: its contract and instances, and the verdict
// and each test's claim at one pinned profile, from the result its files give at that profile. So a page shows
// what every implementation is tested on. The case links to its own page, under reference/corpus/.
import { Rat, yamlToData } from "@caliper-contracts/core";
import { expectedResult, loadCase, testGivens } from "@caliper-contracts/layout";
import { withBase } from "vitepress";
import { computed } from "vue";
import { type DeterminationLike, verdict as verdictOf } from "../../corpus/verdict";
import { withoutKeys } from "../../corpus/yamltext";
import { docsCase } from "../docsCases";

const props = defineProps<{ case: string; at: string }>();

const folder = docsCase(props.case);
const loaded = loadCase(folder).loaded;
if (loaded === undefined) throw new Error(`conformance/docs/${props.case}/ breaks the corpus's form`);
const pinned = loaded.compiled.profiles.find((p) => p.label === props.at);
if (pinned === undefined) throw new Error(`docs/${props.case} is not pinned at ${props.at}`);
const result = expectedResult(loaded, pinned, pinned.profile).result;

// The contract as written, without its name, label and description; and its instances.
const contract = withoutKeys(folder.files.get("contract.yaml") ?? "", ["name", "label", "description"]);
const instances = folder.files.get("instances.yaml")?.trim();

const verdict = computed(() =>
  result.outcome !== "valid" || result.determination === undefined
    ? { kind: "no", text: String(result.outcome) }
    : verdictOf(result.determination as unknown as DeterminationLike, props.at),
);

const show = (v: unknown): string =>
  typeof v === "object" && v !== null && !(v instanceof Rat)
    ? Array.isArray(v)
      ? `[${v.map(show).join(", ")}]`
      : `{${Object.entries(v)
          .map(([k, x]) => `${k}: ${show(x)}`)
          .join(", ")}}`
    : String(v);

// Each test: its given shapes, with its instance, and its outcome here: its witness, or its first failure.
const givens = testGivens(loaded);
const invocations = (result.invocations ?? {}) as Record<string, Record<string, unknown>>;
const calls = loaded.tests.map((t) => {
  const given = givens.get(t.name);
  const data = (given === undefined ? {} : yamlToData(given)) as Record<string, unknown>;
  const asked = `${t.instance === undefined ? "" : `${t.instance} `}${show(data.shapes ?? {})}`;
  const inv = invocations[t.name];
  if (inv === undefined) return { name: t.name, asked, outcome: "doesn't run", why: "" };
  const failures = inv.failures as Record<string, unknown>[] | undefined;
  const first = failures?.[0];
  const why =
    inv.outcome === "accepted"
      ? show(inv.witness)
      : first !== undefined
        ? `${String(first.check)} at ${String(first.at)}${first.value === undefined ? "" : `, value ${show(first.value)}`}`
        : "";
  return { name: t.name, asked, outcome: String(inv.outcome), why };
});

const esc = (s: string) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
const highlight = (source: string) =>
  source
    .split("\n")
    .map((line) => {
      const at = line.search(/(^|\s)#/);
      const code = at < 0 ? line : line.slice(0, at);
      const note = at < 0 ? "" : line.slice(at);
      return (
        esc(code)
          .replace(/"[^"]*"/g, (m) => `<span class="s">${m}</span>`)
          .replace(/(^|[{,\s-])([A-Za-z_][\w.]*)(:)(?=\s|$)/g, '$1<span class="k">$2</span>$3')
          .replace(/\$[a-z]+/g, (m) => `<span class="o">${m}</span>`) + (note ? `<span class="c">${esc(note)}</span>` : "")
      );
    })
    .join("\n");
const contractHtml = highlight(contract);
const instancesHtml = instances === undefined ? undefined : highlight(instances);
</script>

<template>
  <figure class="snippet" :class="verdict.kind">
    <pre><code v-html="contractHtml"></code></pre>
    <pre v-if="instancesHtml !== undefined" class="part"><span class="part-name">instances.yaml</span>
<code v-html="instancesHtml"></code></pre>
    <figcaption>
      <p class="verdict">
        <b>{{ verdict.text }}</b>
        <a class="file" :href="withBase(`/reference/corpus/docs/${props.case}`)">docs/{{ props.case }} at {{ props.at }}</a>
      </p>
      <ul v-if="calls.length" class="calls">
        <li v-for="c in calls" :key="c.name">
          <code>{{ c.name }}</code> <span>{{ c.asked }}</span> {{ c.outcome }} <span>{{ c.why }}</span>
        </li>
      </ul>
      <div class="say"><slot /></div>
    </figcaption>
  </figure>
</template>
