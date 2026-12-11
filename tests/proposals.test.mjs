// The "Submit a problem" rules (lib/proposals-core.ts): what the form accepts, what it refuses, the honeypot, the
// reference and key formats, the owner cookie, and the maths catalogue file an approved proposal becomes. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/proposals.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import {
  EDIT_RE, KEY_RE, OWNER_COOKIE, OWNER_KEY_MIN, REF_RE, addressHash, editTokenHash, isOwner, isReference, mathProposalFile, ownerCookieOf, ownerToken,
  randomEditToken, randomKey, refOf, sameString, statusAfterEdit, validateEdit, validateProposal,
} from "../lib/proposals-core.ts";

const good = {
  domain: "physics",
  title: "  Critical exponent of a model  ",
  statement: "State the exact model and the quantity whose value is unknown, with every assumption written out.",
  why_open: "Listed as open in a 2024 survey; no proof since.",
  references: "https://arxiv.org/abs/2401.00001\nhttps://arxiv.org/abs/2401.00001\n https://example.org/survey ",
  proposer: "someone",
  email: "",
  license: true,
};

test("a complete proposal is accepted and cleaned", () => {
  const r = validateProposal(good);
  assert.equal(r.ok, true);
  assert.equal(r.value.title, "Critical exponent of a model");
  assert.deepEqual(r.value.references, ["https://arxiv.org/abs/2401.00001", "https://example.org/survey"]);
  assert.equal(r.value.email, null);
  assert.equal(r.value.area, null);
});

test("every missing or bad field is reported at once", () => {
  const r = validateProposal({ domain: "chemistry", title: "x", statement: "short", why_open: "", references: "not a link", email: "nope", license: false });
  assert.equal(r.ok, false);
  const fields = r.errors.map((e) => e.field).sort();
  assert.deepEqual(fields, ["domain", "email", "license", "references", "statement", "title", "why_open"]);
});

test("the honeypot marks a bot and nothing else is checked", () => {
  const r = validateProposal({ ...good, website: "http://spam.example" });
  assert.equal(r.ok, false);
  assert.equal(r.bot, true);
});

test("links: http(s) only, no credentials, a real host; at most 10", () => {
  assert.equal(isReference("https://arxiv.org/abs/1234.5678"), true);
  assert.equal(isReference("javascript:alert(1)"), false);
  assert.equal(isReference("https://user:pw@example.org/x"), false);
  assert.equal(isReference("ftp://example.org/file"), false);
  assert.equal(isReference("https://localhost/x"), false);
  const many = Array.from({ length: 11 }, (_, i) => `https://example.org/p${i}`).join("\n");
  assert.equal(validateProposal({ ...good, references: many }).ok, false);
});

test("hidden characters are removed and limits hold", () => {
  const r = validateProposal({ ...good, title: "Critical‮ exponent​ of a model" });
  assert.equal(r.ok, true);
  assert.equal(r.value.title, "Critical exponent of a model");
  assert.equal(validateProposal({ ...good, statement: "x".repeat(8001) }).ok, false);
});

test("references, keys and the owner cookie", async () => {
  assert.equal(refOf(7), "P-0007");
  assert.equal(refOf(12345), "P-12345");
  assert.match(refOf(42), REF_RE);
  assert.match(randomKey(), KEY_RE);
  assert.notEqual(randomKey(), randomKey());
  const key = "k".repeat(OWNER_KEY_MIN);
  const tok = await ownerToken(key);
  assert.equal(await isOwner(tok, key), true);
  assert.equal(await isOwner(tok, key + "x"), false);
  assert.equal(await isOwner(key, key), false, "the cookie holds a hash, never the key");
  assert.equal(await isOwner(await ownerToken("short"), "short"), false, "a short key keeps the page closed");
  assert.equal(await isOwner(null, key), false);
  assert.equal(sameString("abc", "abd"), false);
  assert.equal((await addressHash("1.2.3.4", "salt")).length, 24);
  assert.notEqual(await addressHash("1.2.3.4", "salt"), await addressHash("1.2.3.5", "salt"));
});

test("an approved maths proposal becomes a file tools/proposal_check.py reads", () => {
  const r = validateProposal({ ...good, domain: "math", posed_by: "A. Author" });
  const f = mathProposalFile({ ...r.value, ref: "P-0042" }, "owner-login");
  assert.equal(f.path, "content/proposals/critical-exponent-of-a-model-p-0042.json");
  assert.deepEqual(Object.keys(f.body).sort(), ["authors", "fields", "id", "proposer", "references", "statement", "title", "why_open"]);
  assert.equal(f.body.proposer, "owner-login");
  assert.deepEqual(f.body.authors, ["A. Author"]);
});

test("edit links: a random 32-hex token, only its hash is stored", async () => {
  const t = randomEditToken();
  assert.match(t, EDIT_RE);
  assert.notEqual(t, randomEditToken());
  assert.doesNotMatch(randomKey(), EDIT_RE, "the status key never opens the edit page");
  const h = await editTokenHash(t);
  assert.match(h, /^[0-9a-f]{64}$/);
  assert.equal(h, await editTokenHash(t));
  assert.notEqual(h, t);
  assert.notEqual(h, await editTokenHash(randomEditToken()));
});

test("an edit is checked like a new proposal and changes only what a proposer may change", () => {
  const r = validateEdit({ ...good, domain: "biology", email: "x@example.org", title: "  A corrected   title here " }, "physics");
  assert.equal(r.ok, true);
  assert.deepEqual(Object.keys(r.value).sort(), ["area", "posed_by", "proposer", "references", "statement", "title", "why_open"]);
  assert.equal(r.value.title, "A corrected title here");
  const bad = validateEdit({ ...good, statement: "short", references: "nope", license: false }, "math");
  assert.equal(bad.ok, false);
  assert.deepEqual(bad.errors.map((e) => e.field).sort(), ["license", "references", "statement"]);
  const bot = validateEdit({ ...good, website: "x" }, "math");
  assert.equal(bot.ok, false);
  assert.equal(bot.bot, true);
});

test("a proposer's edit goes back to waiting; the owner's keeps the status", () => {
  for (const s of ["pending", "approved", "rejected"]) {
    assert.equal(statusAfterEdit("proposer", s), "pending");
    assert.equal(statusAfterEdit("owner", s), s);
  }
});

test("the owner cookie is read from the request", () => {
  const req = new Request("https://example.org/api", { headers: { cookie: `a=1; ${OWNER_COOKIE}=abc ; b=2` } });
  assert.equal(ownerCookieOf(req), "abc");
  assert.equal(ownerCookieOf(new Request("https://example.org/api")), null);
});
