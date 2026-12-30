<script setup lang="ts">
// One docs case from the conformance corpus, with the verdict its expected
// result gives at one profile. The case and the result are read from
// conformance-v1/docs/, so a page shows what every implementation is tested on.
import { computed } from "vue";
import { parse } from "yaml";

const files = import.meta.glob("../../../../conformance-v1/docs/*.yaml", {
  query: "?raw",
  import: "default",
  eager: true,
}) as Record<string, string>;

const props = defineProps<{ case: string; at: string }>();

const file = (name: string): string => {
  const text = files[`../../../../conformance-v1/docs/${name}`];
  if (text === undefined) throw new Error(`no corpus file docs/${name}`);
  return text;
};

// The case as written, without the comment that says what it pins.
const source = computed(() =>
  file(`${props.case}.yaml`)
    .split("\n")
    .filter((line, i, all) => !(line.startsWith("#") && all.slice(0, i).every((l) => l.startsWith("#"))))
    .join("\n")
    .trim(),
);

type Needs = { level: string; extensions: string[] };
type Result = {
  profile: Needs;
  outcome: string;
  determination?: { outcome: string; needs?: Needs; free?: string[] };
  invocations?: Record<string, Record<string, unknown>>;
};

const result = computed(() => parse(file(`${props.case}.${props.at}.result.yaml`)) as Result);

const verdict = computed(() => {
  const r = result.value;
  const d = r.determination;
  if (r.outcome !== "valid" || d === undefined) return { kind: "no", text: r.outcome };
  if (d.outcome === "solvable") return { kind: "ok", text: `solvable at ${props.at}` };
  if (d.outcome === "beyond_profile" && d.needs !== undefined) {
    const more = d.needs.extensions.join(" + ");
    const level = d.needs.level === r.profile.level && more !== "" ? "" : d.needs.level;
    return { kind: "up", text: `needs ${[level, more].filter((x) => x !== "").join(" + ")}` };
  }
  if (d.outcome === "undetermined") return { kind: "no", text: `undetermined: ${(d.free ?? []).join(", ")} free` };
  return { kind: "no", text: d.outcome };
});

const show = (v: unknown): string =>
  typeof v === "object" && v !== null
    ? Array.isArray(v)
      ? `[${v.map(show).join(", ")}]`
      : `{${Object.entries(v)
          .map(([k, x]) => `${k}: ${show(x)}`)
          .join(", ")}}`
    : String(v);

// Each invocation's outcome: its witness, or its first failure.
const calls = computed(() =>
  Object.entries(result.value.invocations ?? {}).map(([name, inv]) => {
    const failures = inv.failures as Record<string, unknown>[] | undefined;
    const first = failures?.[0];
    const why =
      inv.outcome === "accepted"
        ? show(inv.witness)
        : first !== undefined
          ? `${String(first.check)} at ${String(first.at)}${first.value === undefined ? "" : `, value ${show(first.value)}`}`
          : "";
    return { name, outcome: String(inv.outcome), why };
  }),
);

const esc = (s: string) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
const html = computed(() =>
  source.value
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
    .join("\n"),
);
</script>

<template>
  <figure class="snippet" :class="verdict.kind">
    <pre><code v-html="html"></code></pre>
    <figcaption>
      <p class="verdict"><b>{{ verdict.text }}</b> <span class="file">docs/{{ props.case }}.{{ props.at }}</span></p>
      <ul v-if="calls.length" class="calls">
        <li v-for="c in calls" :key="c.name"><code>{{ c.name }}</code> {{ c.outcome }} <span>{{ c.why }}</span></li>
      </ul>
      <div class="say"><slot /></div>
    </figcaption>
  </figure>
</template>
