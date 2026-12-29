import DefaultTheme from "vitepress/theme";
import Snippet from "./components/Snippet.vue";
import "./custom.css";

export default {
  extends: DefaultTheme,
  enhanceApp({ app }) {
    app.component("Snippet", Snippet);
  },
};
