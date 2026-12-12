import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { rankOf } from "../lib/badges.ts";

const read = (file) => readFileSync(new URL("../" + file, import.meta.url), "utf8");

test("a tied points badge and a distinct board position can coexist", () => {
  const scores = [8, 4, 4];
  assert.equal(rankOf(scores, scores[2]), 2);
  const profile = read("components/ProfileView.tsx");
  assert.match(profile, /Board position #\$\{rankIdx \+ 1\}/);
  assert.match(profile, /ties listed separately/);
  assert.match(profile, /outside this view/);
  assert.match(read("lib/badges.ts"), /Equal scores share a rank/);
  assert.doesNotMatch(read("lib/badges.ts"), /More points than anyone/);
});
