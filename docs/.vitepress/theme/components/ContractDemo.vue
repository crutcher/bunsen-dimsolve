<script setup lang="ts">
// A docs case, editable, solved live in the browser by the TypeScript trial's
// core. The levels and extensions offered are those the trial implements, so a
// case above them shows its expected result only, from the corpus. `at` is a
// profile label, such as L4 or L2-latent.
import {
  type Extension,
  IMPLEMENTED,
  isExtension,
  LEVELS,
  type Level,
  levelRank,
  profileLabel,
  runCase,
  withinProfile,
  writeYaml,
} from "@caliper-contracts/core";
import { computed, ref } from "vue";

const files = import.meta.glob("../../../../conformance-v1/docs/*.yaml", {
  query: "?raw",
  import: "default",
  eager: true,
}) as Record<string, string>;

const props = defineProps<{ case: string; at: string }>();

const original = files[`../../../../conformance-v1/docs/${props.case}.yaml`] ?? "";
const [atLevel, ...atExtensions] = props.at.split("-");
const asked = { level: atLevel as Level, extensions: atExtensions.filter(isExtension) };
const levels = LEVELS.filter((l) => levelRank(l) <= levelRank(IMPLEMENTED.level));
const live = withinProfile(asked, IMPLEMENTED);
const latentOffered = IMPLEMENTED.extensions.includes("latent");

const text = ref(original);
const level = ref<Level>(live ? asked.level : IMPLEMENTED.level);
const latent = ref(live && asked.extensions.includes("latent"));

const output = computed(() => {
  const extensions: Extension[] = latent.value ? ["latent"] : [];
  try {
    return writeYaml(runCase(text.value, { level: level.value, extensions }));
  } catch (e) {
    return `# the solver failed: ${String(e)}`;
  }
});
const edited = computed(() => text.value !== original);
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
      <button type="button" :disabled="!edited" @click="text = original">Reset</button>
    </div>
    <p v-if="!live" class="demo-note">
      The live solver is the TypeScript trial, which implements {{ profileLabel(IMPLEMENTED) }}. This example needs
      {{ props.at }}, so its verdict above is the corpus's expected result, and the live answer below is
      the trial's: beyond its profile.
    </p>
    <div class="demo-panes">
      <textarea v-model="text" spellcheck="false" aria-label="The case, editable"></textarea>
      <pre class="demo-out" aria-live="polite">{{ output }}</pre>
    </div>
  </div>
</template>
