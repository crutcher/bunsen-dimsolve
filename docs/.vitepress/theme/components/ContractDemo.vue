<script setup lang="ts">
// A case of the corpus, conformance/<case>/, its hand-written files editable, solved live in the browser by the
// TypeScript trial's core. The case document is assembled from the files as every runner assembles it, by the
// TypeScript CLI's corpus layout (assembleDocument). The levels and extensions offered are those the trial
// implements, so a case above them shows its expected result only, from the corpus. `at` is a profile label, such
// as L4 or L2-latent.
import {
  type Extension,
  IMPLEMENTED,
  isExtension,
  LEVELS,
  type Level,
  levelRank,
  profileLabel,
  readCaseNode,
  runRead,
  withinProfile,
  writeYaml,
} from "@caliper-contracts/core";
import { assembleDocument, testOrder } from "@caliper-contracts/layout";
import { computed, reactive, ref } from "vue";
import { onlyKeys, withoutKeys } from "../../corpus/yamltext";
import { corpusCase } from "../corpusCases";

// `standalone` where no verdict from the corpus is shown above the demo, as in the playground.
const props = defineProps<{ case: string; at: string; standalone?: boolean }>();

const folder = corpusCase(props.case);

// The files a reader edits, with only what the case document reads of them: the contract, less its name, label and
// description; the instances; and each test's instance and given shapes, in the tests' order.
const editable: { path: string; text: string }[] = [
  { path: "contract.yaml", text: withoutKeys(folder.files.get("contract.yaml") ?? "", ["name", "label", "description"]) },
  ...(folder.files.has("instances.yaml")
    ? [{ path: "instances.yaml", text: (folder.files.get("instances.yaml") ?? "").trim() }]
    : []),
  ...testOrder(folder.files).map((name) => {
    const path = `tests/${name}.yaml`;
    return { path, text: onlyKeys(folder.files.get(path) ?? "", ["instance", "given"]) };
  }),
];
const original: Record<string, string> = Object.fromEntries(editable.map((f) => [f.path, f.text]));
const order = folder.files.get("tests/index.yaml");

const [atLevel, ...atExtensions] = props.at.split("-");
const asked = { level: atLevel as Level, extensions: atExtensions.filter(isExtension) };
const levels = LEVELS.filter((l) => levelRank(l) <= levelRank(IMPLEMENTED.level));
const live = withinProfile(asked, IMPLEMENTED);
const latentOffered = IMPLEMENTED.extensions.includes("latent");

const texts = reactive<Record<string, string>>({ ...original });
const shown = ref("contract.yaml");
const level = ref<Level>(live ? asked.level : IMPLEMENTED.level);
const latent = ref(live && asked.extensions.includes("latent"));

const output = computed(() => {
  const extensions: Extension[] = latent.value ? ["latent"] : [];
  const files = new Map(Object.entries(texts));
  if (order !== undefined) files.set("tests/index.yaml", order);
  try {
    return writeYaml(runRead(readCaseNode(assembleDocument(files)), { level: level.value, extensions }));
  } catch (e) {
    return `# the solver failed: ${String(e)}`;
  }
});
const edited = computed(() => editable.some((f) => texts[f.path] !== f.text));
const reset = () => Object.assign(texts, original);
</script>

<template>
  <div class="demo">
    <div class="demo-bar">
      <b>Try it</b>
      <label>Level
        <select v-model="level" :disabled="!live">
          <option v-for="l in levels" :key="l" :value="l">{{ l }}</option>
        </select>
      </label>
      <label v-if="latentOffered"><input v-model="latent" type="checkbox" :disabled="!live" /> latent</label>
      <button type="button" :disabled="!edited" @click="reset">Reset</button>
    </div>
    <p v-if="!live" class="demo-note">
      The live solver is the TypeScript trial, which implements {{ profileLabel(IMPLEMENTED) }}. This example needs
      {{ props.at }}, so {{ props.standalone ? "its expected result is on its page" : "its verdict above is the corpus's expected result" }},
      and the live answer below is the trial's: beyond its profile.
    </p>
    <div class="demo-files" role="tablist" aria-label="The case's files">
      <button
        v-for="f in editable"
        :key="f.path"
        type="button"
        role="tab"
        :aria-selected="shown === f.path"
        :class="{ on: shown === f.path, changed: texts[f.path] !== f.text }"
        @click="shown = f.path"
      >{{ f.path }}</button>
    </div>
    <div class="demo-panes">
      <textarea v-model="texts[shown]" spellcheck="false" :aria-label="`${shown}, editable`"></textarea>
      <pre class="demo-out" aria-live="polite">{{ output }}</pre>
    </div>
  </div>
</template>
