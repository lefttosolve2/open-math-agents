import test from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { gzipSync } from "node:zlib";

function fixture(t) {
  const d = fs.mkdtempSync(path.join(os.tmpdir(), "oma-catalog-"));
  t.after(() => fs.rmSync(d, { recursive: true, force: true }));
  for (const dir of ["scripts", "statements", "content", "public", "lib", "data"]) fs.mkdirSync(path.join(d, dir));
  for (const file of ["scripts/build_statements.mjs", "scripts/build_data.mjs", "lib/auditstatic.ts"])
    fs.copyFileSync(new URL("../" + file, import.meta.url), path.join(d, file));
  const read = file => fs.readFileSync(path.join(d, file), "utf8");
  const write = (file, data) => fs.writeFileSync(path.join(d, file), data);
  const run = name => execFileSync(process.execPath, ["scripts/" + name + ".mjs"], { cwd: d });
  return { read, write, run };
}

test("extract the full target, including internal proofs, for both accepted placeholder forms", t => {
  const { read, write, run } = fixture(t);
  const type = '∀ sorry₀ : ℕ, let x := sorry₀; let sorry℘ := x; let y := sorry℘; let h : 0 < 5 := by decide\n  "x := by sorry" = "x := by sorry" ∧ ∀ «n--m» : ℕ, «n--m» < 5';
  for (const [i, body] of ["sorry", "by\n  sorry", "by /- reason -/ sorry"].entries())
    write("statements/t" + i + ".lean", "/- /- nested -/ theorem main : False := by sorry -/\n" +
      "theorem main : " + type + " := " + body + "\n-- := sorry\n");
  run("build_statements");
  const entries = Object.values(JSON.parse(read("data/statements.json")));
  assert.equal(entries.length, 3);
  for (const entry of entries) assert.equal(entry.lean, "theorem main : " + type);
});

test("same-count statement and MathOverflow edits invalidate only their own import version", t => {
  const { read, write, run } = fixture(t);
  const data = (key, v) => write("data/" + key + ".json", JSON.stringify(v));
  data("catalog", { meta: { upstreamCommit: "a".repeat(40) }, problems: [] });
  data("extra", { problems: [{ id: "p", title: "x".repeat(69) + "𝒜", source: "Test", fields: [], tags: [], fame: 1 }] });
  data("extra2", { rows: [] });
  data("status_overrides", { entries: [] });
  write("content/open_review.json", "{}");
  write("data/fc_files.json.gz", gzipSync("{}"));
  function build(lean, question) {
    data("statements", { p: { lean, decl: "Test.main" } });
    write("data/extra3.json.gz", gzipSync(JSON.stringify({ meta: { total: 1 },
      rows: [[1, "T", [], [], 1, 2, 0, "2020", "A", question]] })));
    run("build_data");
    const title = JSON.parse(read("public/map-data.json")).rows.find(r => r[0] === "p")[1];
    assert.equal(title, "x".repeat(69));
    return ["", "-mo"].map(part => {
      const v = read("data/gen/version" + part + ".txt").trim();
      assert.ok(read("data/gen/catalog" + part + ".sql").endsWith("'" + v + "');\n"));
      return v;
    });
  }
  const a = build("x < y", "old"), b = build("x ≤ y", "old"), c = build("x ≤ y", "new");
  assert.deepEqual(c, build("x ≤ y", "new"));
  assert.equal(a[1], b[1]);
  assert.equal(b[0], c[0]);
  assert.notEqual(a[0], b[0]);
  assert.notEqual(b[1], c[1]);
  const versions = ["𝒜", "𝒝"].map(letter => {
    write("data/fc_files.json.gz", gzipSync(JSON.stringify({ file: " ".repeat(11999) + letter })));
    const [v] = build("x ≤ y", "new");
    const sql = read("data/gen/catalog.sql");
    assert.ok(sql.includes(letter) && !sql.includes("�"));
    return v;
  });
  assert.notEqual(...versions);
});

test("a quoted character does not start a quoted identifier", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main : ∀ c : Char, c ≠ '«' → c.val ≠ 171";
  write("statements/c.lean", target + " := by sorry");
  run("build_statements");
  assert.equal(JSON.parse(read("data/statements.json")).c.lean, target);
});

test("a theorem heading with explicit and implicit binders retains the entire signature", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main {α : Type} [Inhabited α] (n : α) : n = n";
  write("statements/b.lean", target + " := by sorry");
  run("build_statements");
  assert.equal(JSON.parse(read("data/statements.json")).b.lean, target);
});

test("double quotes in characters do not swallow the proof or truncate a literal", t => {
  const { read, write, run } = fixture(t);
  const target = `theorem main : ∀ c : Char, c ≠ '"' → c.toNat ≠ 34`;
  write("statements/q.lean", target + " := by sorry");
  const withString = 'theorem\n  main : "--" = "--"';
  write("statements/s.lean", withString + " /- proof -/ := sorry");
  run("build_statements");
  const shown = JSON.parse(read("data/statements.json"));
  assert.equal(shown.q.lean, target);
  assert.equal(shown.s.lean, withString);
});

test("raw string interiors retain no authority over subsequent declarations", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main : quoted.length = 3";
  write("statements/raw.lean", 'def quoted : String := r#"a"b"#\n' + target + " := by sorry");
  run("build_statements");
  assert.equal(JSON.parse(read("data/statements.json")).raw.lean, target);
});

test("the outer Lean comment opener consumes its third character", t => {
  const { read, write, run } = fixture(t);
  const target = "theorem main : (1:Nat) < 3";
  write("statements/c.lean", "/-/- test -/\n" + target + " := by sorry");
  run("build_statements");
  assert.equal(JSON.parse(read("data/statements.json")).c.lean, target);
});
