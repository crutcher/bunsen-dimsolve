<script setup lang="ts">
// A docs case, editable, solved live in the browser by the TypeScript trial's
// core. The levels offered are those the trial implements, so a case above
// them shows its expected result only, from the corpus.
import { IMPLEMENTED, LEVELS, type Level, levelRank, runCase, writeYaml } from "@dimsolve/core";
import { computed, ref } from "vue";

const files = import.meta.glob("../../../../conformance/docs/*.yaml", {
  query: "?raw",
  import: "default",
  eager: true,
}) as Record<string, string>;

const props = defineProps<{ case: string; at: Level }>();

const original = files[`../../../../conformance/docs/${props.case}.yaml`] ?? "";
const levels = LEVELS.filter((l) => levelRank(l) <= levelRank(IMPLEMENTED.level));
const live = levelRank(props.at) <= levelRank(IMPLEMENTED.level);

const text = ref(original);
const level = ref<Level>(live ? props.at : IMPLEMENTED.level);

const output = computed(() => {
  try {
    return writeYaml(runCase(text.value, { level: level.value, extensions: [] }));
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
      <button type="button" :disabled="!edited" @click="text = original">Reset</button>
    </div>
    <p v-if="!live" class="demo-note">
      The live solver is the TypeScript trial, which implements up to {{ IMPLEMENTED.level }}. This example needs
      {{ props.at }}, so its verdict above is the corpus's expected result, and the live answer below is
      the trial's: beyond its profile.
    </p>
    <div class="demo-panes">
      <textarea v-model="text" spellcheck="false" aria-label="The case, editable"></textarea>
      <pre class="demo-out" aria-live="polite">{{ output }}</pre>
    </div>
  </div>
</template>
