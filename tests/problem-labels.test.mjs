import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import ts from "typescript";
import * as jsx from "react/jsx-runtime";
import React from "react";
import { renderToStaticMarkup } from "react-dom/server";

// Render isolated components without the router, title formatter or site data.
function component(name) {
  const source = readFileSync(new URL(`../components/${name}.tsx`, import.meta.url), "utf8");
  const { outputText } = ts.transpileModule(source, {
    compilerOptions: { jsx: ts.JsxEmit.ReactJSX, module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 },
  });
  const exports = {};
  const imports = { react: React, "react/jsx-runtime": jsx, "@/components/Link": { default: "a" },
    "@/components/Title": { default: () => null }, "./ProblemRow": { default: () => null } };
  new Function("require", "exports", outputText)((id) => imports[id] ?? {}, exports);
  return (props) => renderToStaticMarkup(React.createElement(exports.default, props));
}

const row = component("ProblemRow");
const base = { id: "example", kind: "open", fields: [], difficulty: 1 };
test("only outstanding problems invite a proof", () => {
  assert.match(row({ p: base }), /find a proof/);
  for (const kind of ["open", "unformalized"]) {
    for (const status of [{ pending: true }, { solved: true }]) {
      const html = row({ p: { ...base, kind, ...status } });
      assert.doesNotMatch(html, /find a proof|needs a Lean statement/);
      assert.match(html, status.pending ? /Proof accepted · being verified/ : />Solved</);
    }
  }
  assert.match(row({ p: { ...base, kind: "known", solved: true } }), /Formalized in Lean/);
  assert.match(row({ p: { ...base, kind: "warmup", solved: true } }), /Warm-up done/);
});

test("math total covers both stages", () => {
  const html = component("HomeDomains")({ mathOpen: 7, physicsOpen: 0 });
  assert.match(html, /7<\/span>/);
  assert.match(html, /still need a Lean statement/);
});

test("search filters describe proof acceptance", () => {
  const html = component("Search")({ initial: { total: 0, items: [] }, counts: {}, sources: [], fields: [] });
  assert.match(html, /value="only">Proof accepted by Lean/);
  assert.match(html, /value="hide">No accepted proof/);
});
