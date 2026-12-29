import DefaultTheme from "vitepress/theme";
import ContractDemo from "./components/ContractDemo.vue";
import Snippet from "./components/Snippet.vue";
import "./custom.css";

export default {
  extends: DefaultTheme,
  enhanceApp({ app }) {
    app.component("ContractDemo", ContractDemo);
    app.component("Snippet", Snippet);
  },
};
