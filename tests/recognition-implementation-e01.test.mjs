import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { assessE01Window, e01AcceptedRelease } from "../lib/recognition/implementation/e01.mjs";

const digest = value => createHash("sha256").update(String(value)).digest("hex");
const oid = value => createHash("sha1").update(String(value)).digest("hex");
const scope = { targetId: "fixture-proof", statementDigest: digest("statement"), metricDigest: digest("pinned metric") };

function release(position, prior, next, incumbentChars, candidateChars, kind = "shorter") {
  return {
    position, kind, statementDigest: scope.statementDigest,
    repositoryEvidence: {
      pr: { head: oid(`candidate ${next}`) },
      artifact: { path: "proofs/fixture-proof.lean", sha256: digest(next) },
      publication: { status: "verified", historyRelation: "first_parent", landed: oid(`release ${position}`),
        firstParent: oid(`previous commit ${position}`), priorArtifact: { sha256: digest(prior) } },
      verification: { status: "accepted", problem: "fixture-proof" },
    },
    measurement: { metricDigest: scope.metricDigest, incumbentDigest: digest(prior), candidateDigest: digest(next), incumbentChars, candidateChars },
  };
}

function window(releases, overrides = {}) {
  return { scope, checkpoint: { coverage: "complete", position: 0, incumbentDigest: digest("a"), incumbentChars: 2000, bestPriorChars: 2000 },
    through: releases.length, releases, ...overrides };
}

function assertNoPayment(value) {
  assert.deepEqual([value.amountMinor, value.allocations, value.earned, value.issuanceEnabled], [null, [], false, false]);
}

test("a chained improvement conserves its endpoint delta despite splitting, order or mirrored evidence", () => {
  const first = release(1, "a", "b", 2000, 1800);
  const second = release(2, "b", "c", 1800, 1600);
  const together = assessE01Window(window([release(1, "a", "c", 2000, 1600)]));
  const separate = assessE01Window(window([first, second]));
  assert.equal(together.scopeKey, separate.scopeKey);
  assert.equal(together.cumulativeLexicalChars, 400);
  assert.equal(separate.cumulativeLexicalChars, 400);
  assert.deepEqual(separate.improvements.map(row => row.lexicalIncrementChars), [200, 200]);
  assert.deepEqual(assessE01Window(window([second, { ...first, suppliedBand: "major", manualAmount: 2000 }, first], { through: 2 })), separate);
  assertNoPayment(separate);
});

test("a later longer released representation cannot inflate the comparable historical minimum", () => {
  const first = release(1, "a", "b", 2000, 1600);
  const formatting = release(2, "b", "c", 1600, 2200, "maintenance");
  const restoresSome = release(3, "c", "d", 2200, 1800);
  const further = release(4, "d", "e", 1800, 1500);
  const result = assessE01Window(window([first, formatting, restoresSome, further]));
  assert.deepEqual(result.improvements.map(row => row.lexicalIncrementChars), [400, 0, 0, 100]);
  assert.equal(result.improvements[2].status, "no_new_shortest_proof_basis");
  assert.equal(result.cumulativeLexicalChars, 500);
  assert.equal(result.bestComparableChars, 1500);
  assertNoPayment(result);
});

test("a stale concurrent baseline or conflicting publication slot fails closed", () => {
  const first = release(1, "a", "b", 2000, 1800);
  const concurrent = release(2, "a", "c", 2000, 1600);
  assert.equal(assessE01Window(window([first, concurrent])).reason, "conflicting_incumbent_or_artifact");
  assert.equal(assessE01Window(window([first, { ...concurrent, position: 1 }], { through: 1 })).reason, "conflicting_release_position");
  assert.equal(assessE01Window(window([first], { through: 2 })).reason, "release_sequence_incomplete");
  const staleMeasurement = release(2, "b", "c", 1800, 1600);
  staleMeasurement.measurement.incumbentDigest = digest("a");
  assert.equal(assessE01Window(window([first, staleMeasurement])).reason, "unbound_release_evidence");
});

test("accepted publication, exact statement, metric and coverage are all necessary", () => {
  const changes = [
    row => { row.repositoryEvidence.publication.status = "unmerged"; },
    row => { row.repositoryEvidence.publication.historyRelation = "ancestor_only"; },
    row => { row.repositoryEvidence.verification.status = "outcome_missing"; },
    row => { row.repositoryEvidence.verification.problem = "other-proof"; },
    row => { row.statementDigest = digest("other statement"); },
    row => { row.measurement.metricDigest = digest("other metric"); },
  ];
  for (const change of changes) {
    const row = release(1, "a", "b", 2000, 1400);
    change(row);
    assert.equal(assessE01Window(window([row])).reason, "unbound_release_evidence");
  }
  const tooSmall = release(1, "a", "b", 2000, 1901);
  assert.equal(assessE01Window(window([tooSmall])).reason, "legacy_length_gate_not_met");
  const missingCheckpoint = window([release(1, "a", "b", 2000, 1400)]);
  missingCheckpoint.checkpoint.bestPriorChars = null;
  assert.equal(assessE01Window(missingCheckpoint).reason, "incomplete_comparable_release_history");
  assert.equal(e01AcceptedRelease(null), null);
});

test("equivalent E01/E02 effects are grouped and unknown or stale accounting stays unresolved", () => {
  const candidate = window([release(1, "a", "b", 2000, 1600)]);
  const first = assessE01Window(candidate);
  const scopeKey = first.scopeKey;
  const coverage = { scopeKey, coverage: "complete", through: 1, awards: [] };
  assert.equal(first.improvements[0].status, "same_purpose_accounting_unresolved");
  assert.equal(assessE01Window(candidate, coverage).improvements[0].status, "valuation_rule_unavailable");
  assert.equal(assessE01Window(candidate, { ...coverage, through: 0 }).improvements[0].status, "same_purpose_accounting_unresolved");
  const receipt = { scopeKey, candidateDigest: digest("b"), status: "settled", effect: "equivalent" };
  for (const category of ["E01", "E02"]) {
    const duplicate = assessE01Window(candidate, { ...coverage, awards: [{ ...receipt, category }] });
    assert.equal(duplicate.improvements[0].status, "equivalent_existing_award");
    assertNoPayment(duplicate);
  }
  const ambiguous = { ...receipt, category: "E02", candidateDigest: digest("other revision"), effect: "unresolved" };
  assert.equal(assessE01Window(candidate, { ...coverage, awards: [ambiguous] }).improvements[0].status, "same_purpose_accounting_unresolved");
  const distinct = { ...ambiguous, effect: "distinct" };
  assert.equal(assessE01Window(candidate, { ...coverage, awards: [distinct] }).improvements[0].status, "valuation_rule_unavailable");
});
