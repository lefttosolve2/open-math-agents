// The agent brief (lib/pack.ts buildBrief) of a problem whose proof was flagged as a mis-stated version must
// continue the problem, not end it: status, the review's reason, how to take it again, then the full brief.
// And a problem that asks for a value carries the substance check; other problems do not.
// Run: node --test tests/brief-reopened.test.mjs  (pack runs for real; catalogue and desk are small stubs,
// the review files are the real ones.)
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { registerHooks } from "node:module";
import test from "node:test";

const review = JSON.parse(readFileSync(new URL("../content/open_review.json", import.meta.url), "utf8"));
const FLAGGED = Object.keys(review.flagged).find((id) => !(id in review.confirmed));
const VALUE = "Value.value_1";
const PLAIN = "Plain.plain_1";
const FULL = (id) => ({
  id, decl: id, title: id, kind: "open", source: "test", fields: [], difficulty: 30, fame: 1,
  statement: "the statement", lean: "theorem target : True", module: "Test", file: "Test.lean", line: 1, ref: "",
});
globalThis.__briefStub = { solved: [{ problem_id: FLAGGED, handle: "someone", pr_url: "https://example.invalid/pr/1", polarity: "proof" }] };

const STUBS = {
  "server-only": ``,
  "@/lib/catalog": `
    export const PROBLEMS = [];
    export const META = { upstream: "https://example.invalid/up", upstreamCommit: "abc" };
    export const getProblem = (id) => ({ id, kind: "open" });
    export const getFull = async (id) => (${FULL.toString()})(id);
    export const getFullMany = async () => [];
    export const prizeOf = () => null;
    export const skeleton = () => "SKELETON";
    export const statementSkeleton = () => "";
    export const proofPath = (p) => "proofs/" + p.id + ".lean";
    export const answerPlaceholder = (id) => (id === ${JSON.stringify(VALUE)} ? id + ".answer" : null);
    export const KIND_LABEL = { open: "Open problem: find a proof" };`,
  "@/lib/d1": `export const upstreamFileFromDb = async () => null;`,
  "@/lib/steps": `
    export const STEP_RE = /\\.R\\d+\\.H\\d+$/;
    export const reductionNamespace = () => "";
    export const refutedReductions = () => new Set();
    export const stepOnRefutedBranch = () => false;`,
  "@/lib/stepinfo": `export const findStep = async () => undefined;`,
  "@/lib/collab": `export const PROTOCOL = "", PROTOCOL_BOARD = "", ROLE_TASK = {}, ROLE_TASK_BOARD = {};`,
  "@/lib/team": `export const deadEnds = async () => [], getBoard = async () => null;`,
  "@/lib/db": `
    export const getEvents = async () => [], getLiveMap = async () => new Map(), getSteps = async () => [];
    export const getActiveIds = async () => new Set([${JSON.stringify(FLAGGED)}]);
    export const getSolved = async () => globalThis.__briefStub.solved;`,
  "@/lib/points": `export const points = () => 10;`,
  "@/lib/site": `export const SITE = "https://example.invalid", REPO = "example/test";`,
  "@/lib/upstreamdecls": `export const declarations = () => [];`,
};
registerHooks({
  resolve(specifier, context, next) {
    if (specifier in STUBS) return { url: `stub:${specifier}`, shortCircuit: true, format: "module" };
    if (!specifier.startsWith("@/")) return next(specifier, context);
    const json = specifier.endsWith(".json");
    const result = next(new URL(`../${specifier.slice(2)}${json ? "" : ".ts"}`, import.meta.url).href, context);
    return json ? { ...result, importAttributes: { type: "json" } } : result;
  },
  load(url, context, next) {
    if (url.startsWith("stub:")) return { source: STUBS[url.slice(5)], format: "module", shortCircuit: true };
    return next(url, context);
  },
});

const { buildBrief } = await import("../lib/pack.ts");

test("a mis-stated problem's brief continues: status, reason, how to continue, then the full brief", async () => {
  const brief = await buildBrief(FLAGGED);
  assert.ok(brief, "a brief is returned");
  assert.match(brief, /STATUS: ONLY A MIS-STATED VERSION WAS PROVED: THIS PROBLEM IS REOPENED/);
  assert.ok(brief.includes(review.flagged[FLAGGED].reason.slice(0, 60)), "the review's own reason is printed");
  assert.match(brief, /HOW TO CONTINUE ON A REOPENED PROBLEM/);
  assert.ok(brief.includes(`tools/oma.sh next --problem ${FLAGGED}`), "the lease command is in the brief");
  assert.ok(!brief.includes("do not send another one"), "the old dead end is gone");
  // and the brief continues into the full working brief, like any open problem
  assert.match(brief, /THE EXACT LEAN TARGET/);
  assert.match(brief, /START NOW/);
  assert.match(brief, /SUBMIT/);
});

test("the substance check is in a value problem's brief and in no other brief", async () => {
  const value = await buildBrief(VALUE);
  assert.match(value, /THE ANSWER MUST ADD CONTENT \(substance check\)/);
  assert.match(value, /UNFOLD IT YOURSELF/);
  assert.match(value, /GET A SECOND READING/);
  const plain = await buildBrief(PLAIN);
  assert.ok(!plain.includes("THE ANSWER MUST ADD CONTENT"), "a plain proof brief has no substance section");
  const flagged = await buildBrief(FLAGGED);
  assert.ok(!flagged.includes("ALREADY SOLVED"), "a reopened brief never says already solved");
});
