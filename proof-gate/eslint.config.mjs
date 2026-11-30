import tseslint from "typescript-eslint";
import gdp from "@gdp-ts/core/lint/eslint";

export default [
  ...tseslint.configs.recommended,
  ...gdp({
    strict: true,
    proofs: ["**/proofs/**"],
    allowAssertions: ["**/lib/ids.ts"],
  }),
  {
    files: ["src/proofs/*.ts"],
    rules: {
      "@typescript-eslint/no-empty-object-type": ["error", { allowInterfaces: "with-single-extends" }],
    },
  },
  {
    files: ["src/mistakes.ts"],
    rules: {
      "@typescript-eslint/ban-ts-comment": "off",
      "@typescript-eslint/no-unused-vars": "off",
    },
  },
];
