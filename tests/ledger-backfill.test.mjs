// tools/ledger_backfill.mjs against a local repository: only main's own first-parent history names pull requests.
// Run: node --experimental-strip-types --no-warnings --test tests/ledger-backfill.test.mjs (no network: --prs cache).
import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

const TOOL = path.resolve(import.meta.dirname, "../tools/ledger_backfill.mjs");
const ID = ["-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false"];

function git(dir, ...a) {
  const r = spawnSync("git", ["-C", dir, ...ID, ...a], { encoding: "utf8" });
  if (r.status !== 0) throw new Error(`git ${a.join(" ")}: ${r.stderr}`);
  return r.stdout.trim();
}
function add(dir, file, text, subject) {
  fs.mkdirSync(path.join(dir, path.dirname(file)), { recursive: true });
  fs.writeFileSync(path.join(dir, file), text);
  git(dir, "add", file);
  git(dir, "commit", "-q", "-m", subject);
}

test("branch commits reached through a merge do not name pull requests; the merge itself does", () => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "oma-backfill-"));
  try {
    git(dir, "init", "-q", "-b", "main");
    add(dir, "README", "x\n", "start");
    add(dir, "statements/a.lean", "theorem main : True := trivial\n", "a (#1)");
    git(dir, "checkout", "-q", "-b", "contrib");
    // A contributor's branch commit whose subject names another pull request (#7, merged by someone else).
    add(dir, "proofs/forged.lean", "-- p\n", "forged (#7)");
    add(dir, "proofs/a.lean", "-- proof of a\n", "wip");
    git(dir, "checkout", "-q", "main");
    add(dir, "proofs/b.lean", "-- proof of b\n", "b (#7)");
    // The merger's merge of the contributor's PR #9 (tools/git_merge.sh: two parents, head second).
    git(dir, "merge", "-q", "--no-ff", "contrib", "-m", "a (#9)");
    // A one-file merge, as git_merge.sh makes for a single-file PR.
    git(dir, "checkout", "-q", "-b", "c2", "HEAD~0");
    add(dir, "proofs/c.lean", "-- proof of c\n", "c (#11)");
    git(dir, "checkout", "-q", "main");
    git(dir, "commit", "-q", "--allow-empty", "-m", "unrelated");
    git(dir, "merge", "-q", "--no-ff", "c2", "-m", "c (#12)");
    const out = path.join(dir, "out");
    fs.mkdirSync(out);
    const prs = [1, 7, 9, 11, 12].map((n) => JSON.stringify({ number: n, login: `u${n}`, merged_at: "2026-12-01T00:00:00Z",
      base: "main", body: "Agent: a\nModel: m" })).join("\n");
    fs.writeFileSync(path.join(out, "prs.jsonl"), prs + "\n");
    const r = spawnSync("node", ["--experimental-strip-types", "--no-warnings", TOOL, out, "--ref", "main", "--repo", "o/r"],
      { cwd: dir, encoding: "utf8" });
    assert.equal(r.status, 0, r.stderr);
    const got = fs.readFileSync(path.join(out, "entries.jsonl"), "utf8").trim().split("\n").map((l) => JSON.parse(l));
    const byPr = Object.fromEntries(got.map((e) => [e.pr, `${e.handle} ${e.path} ${e.kind}`]));
    assert.deepEqual(byPr, {
      1: "u1 statements/a.lean statement",
      7: "u7 proofs/b.lean proof", // main's own squash commit, not the branch commit "forged (#7)"
      12: "u12 proofs/c.lean proof", // the merger's one-file merge, seen against its first parent
    });
    // #9 merged two files (proofs/forged.lean, proofs/a.lean): not a one-file entry. #11 is a branch commit.
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
});
