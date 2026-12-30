<script setup lang="ts">
// The playground: any case of the corpus, chosen from a selector in the corpus's order, solved live in the browser
// by the TypeScript trial's core (ContractDemo). `?case=<path>` chooses the case, and the address follows the choice.
import { IMPLEMENTED, profileLabel } from "@caliper-contracts/core";
import { withBase } from "vitepress";
import { computed, onMounted, ref, watch } from "vue";
import { parse } from "yaml";
import { caseGroups, caseLevel, corpusCase } from "../corpusCases";
import ContractDemo from "./ContractDemo.vue";

const groups = caseGroups();
const all = groups.flatMap((g) => g.cases);
const chosen = ref(all[0] ?? "");

onMounted(() => {
  const asked = new URLSearchParams(window.location.search).get("case");
  if (asked !== null && all.includes(asked)) chosen.value = asked;
});
watch(chosen, (id) => {
  const url = new URL(window.location.href);
  url.searchParams.set("case", id);
  window.history.replaceState(window.history.state, "", url);
});

const label = computed(() => {
  const doc = parse(corpusCase(chosen.value).files.get("contract.yaml") ?? "") as { label?: unknown } | null;
  return typeof doc?.label === "string" ? doc.label : chosen.value;
});
const level = computed(() => caseLevel(chosen.value));
// The demo opens at the case's level; where no profile solves it, or it is invalid, at the trial's own profile.
const at = computed(() =>
  level.value === undefined || level.value === "never" ? profileLabel(IMPLEMENTED) : level.value,
);
const levelWords = computed(() =>
  level.value === undefined
    ? "invalid: no profile reads it"
    : level.value === "never"
      ? "never: no profile solves it"
      : `level ${level.value}`,
);
</script>

<template>
  <div class="playground">
    <label class="playground-pick">
      Case
      <select v-model="chosen">
        <optgroup v-for="g in groups" :key="g.path" :label="g.title">
          <option v-for="c in g.cases" :key="c" :value="c">{{ c }}</option>
        </optgroup>
      </select>
    </label>
    <p>
      <b>{{ label }}</b>, {{ levelWords }}.
      <a :href="withBase(`/reference/corpus/${chosen}`)">Its page</a> has every test's expected result.
    </p>
    <ContractDemo :key="chosen" :case="chosen" :at="at" standalone />
  </div>
</template>
