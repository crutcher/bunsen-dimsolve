import DefaultTheme from "vitepress/theme";
import ContractDemo from "./components/ContractDemo.vue";
import Playground from "./components/Playground.vue";
import Snippet from "./components/Snippet.vue";
import "./custom.css";

export default {
  extends: DefaultTheme,
  enhanceApp({ app }) {
    app.component("ContractDemo", ContractDemo);
    app.component("Playground", Playground);
    app.component("Snippet", Snippet);
  },
};
