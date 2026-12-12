import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import test from "node:test";
import { evaluateTransfer, captureTransferStream, transferPolicy } from "../lib/recognition/implementation/transfer.mjs";

const sha = value => createHash("sha256").update(value).digest("hex");

function fixture() {
  const originDigest = sha("origin"), useDigest = sha("use");
  const repository = { id: 1471973920 };
  return {
    origin: { repository, artifact: { sha256: originDigest },
      publication: { status: "verified", mergedAt: "2026-01-01T10:00:00Z" },
      roles: { submitter: { providerAccountId: "github:234", observedLogin: "source-old-name" } } },
    use: { repository, artifact: { sha256: useDigest },
      publication: { status: "verified", mergedAt: "2026-01-02T10:00:00Z" },
      roles: { submitter: { providerAccountId: "github:345", observedLogin: "downstream" } },
      verification: { status: "accepted", problem: "lemma-one", polarity: "proof" } },
    link: { protocol: "localized-quotient-remainder-v1", repositoryId: repository.id, target: "lemma-one",
      effect: sha("equivalent-effect"), originDigest, useDigest, attributedActor: "github:234",
      originIsAncestorOfSubmittedUse: true, attribution: "explicit-bound-origin",
      implementation: "corroborated-in-accepted-derivation", scope: "verified-local-proof-construction" },
    review: { originPriority: "no_conflict_observed", independence: "different_source_actors",
      historicalOverlap: "unknown", conflictEvidenceDigest: null },
  };
}

function check(input, status, reason) {
  const outcome = evaluateTransfer(input);
  assert.equal(outcome.status, status);
  if (reason) assert.ok(outcome.reasons.includes(reason), JSON.stringify(outcome));
  assert.equal(outcome.policyDigest, transferPolicy.policyDigest);
  assert.equal(outcome.valuation, null);
  assert.equal(outcome.beneficiary, null);
  assert.equal(outcome.earned, false);
  assert.equal(outcome.issuanceEnabled, false);
  return outcome;
}

test("complete scoped facts replay deterministically and do not imply valuation or clearance", () => {
  const input = fixture();
  const outcome = check(input, "transfer-demonstrated");
  assert.deepEqual(evaluateTransfer(structuredClone(input)), outcome);
  input.origin.roles.submitter.observedLogin = "same-actor-after-a-rename";
  assert.deepEqual(evaluateTransfer(input), outcome);
  assert.equal(outcome.entitlement, "unresolved");
  assert.equal(outcome.accounting, "unknown");
});

test("superficial citation, absent acceptance, wrong repository and drifted exact artifact fail closed", () => {
  for (const [modify, reason] of [
    [input => { input.link.implementation = "citation-only"; }, "citation_or_implementation_does_not_establish_actual_mathematical_use"],
    [input => { input.use.verification.status = "unresolved"; }, "existing_exact_accepted_verification_missing"],
    [input => { input.use.verification.polarity = "disproof"; }, "existing_exact_accepted_verification_missing"],
    [input => { input.use.repository = { id: 12 }; }, "exact_semantic_link_not_available"],
    [input => { input.use.artifact.sha256 = sha("edited-file"); }, "exact_semantic_link_not_available"],
    [input => { input.link = null; }, "exact_semantic_link_not_available"],
  ]) {
    const input = fixture();
    modify(input);
    check(input, "pending", reason);
  }
});

test("same stable actor across aliases, wrong actor and downstream precedence are held", () => {
  for (const [modify, reason] of [
    [input => { input.use.roles.submitter.providerAccountId = "github:234"; }, "same_stable_source_actor"],
    [input => { input.link.attributedActor = "github:786"; }, "attributed_actor_does_not_match_exact_origin"],
    [input => { input.link.originIsAncestorOfSubmittedUse = false; }, "original_work_not_proven_to_precede_downstream_submission"],
    [input => { input.origin.publication.mergedAt = "2026-01-03T10:00:00Z"; }, "original_work_not_proven_to_precede_downstream_submission"],
  ]) {
    const input = fixture();
    modify(input);
    check(input, "held", reason);
  }
});

test("copied origin, independently rediscovered route, reciprocal credits and equivalent recognition are handled independently", () => {
  for (const [field, value, status, reason] of [
    ["originPriority", "copied", "held", "earlier_equivalent_origin_disputes_priority"],
    ["independence", "rediscovered", "held", "prior_independent_implementation_disputes_transfer"],
    ["independence", "reciprocal", "held", "reciprocal_claims_require_independent_effect_evidence"],
    ["historicalOverlap", "equivalent", "duplicate", "equivalent_same_purpose_recognition_established"],
  ]) {
    const input = fixture();
    input.review[field] = value;
    check(input, "pending", "provenance_or_overlap_context_not_bound");
    input.review.conflictEvidenceDigest = sha("independent retained evidence");
    check(input, status, reason);
  }
});

test("a new route, publication or target use cannot multiply the same effect", () => {
  const first = fixture(), second = fixture(), third = fixture(), alternative = fixture();
  second.use.artifact.sha256 = second.link.useDigest = sha("later edition");
  third.use.verification.problem = third.link.target = "lemma-in-another-proof";
  alternative.link.effect = sha("possibly different effect for same target");
  const inputs = [first, second, third, alternative];
  const outcomes = captureTransferStream(inputs);
  assert.deepEqual(outcomes, captureTransferStream(structuredClone(inputs)));
  assert.deepEqual(outcomes.map(outcome => outcome.status), ["transfer-demonstrated", "duplicate", "duplicate", "held"]);
  assert.equal(outcomes[0].workId, outcomes[2].workId);
  assert.ok(outcomes[3].reasons.includes("distinct_effects_in_same_target_need_canonical_overlap_mapping"));
});

test("verified same-purpose recognition survives alternate views and arrival order", () => {
  const equivalent = fixture();
  equivalent.review.historicalOverlap = "equivalent";
  equivalent.review.conflictEvidenceDigest = sha("independently verified equivalent recognition");
  const unclassified = fixture();
  unclassified.use.artifact.sha256 = unclassified.link.useDigest = sha("later edition with missing overlap view");
  for (const stream of [[equivalent, unclassified], [unclassified, equivalent]]) {
    const decisions = captureTransferStream(stream);
    assert.equal(decisions[0].workId, decisions[1].workId);
    for (const decision of decisions) {
      assert.equal(decision.status, "duplicate");
      assert.equal(decision.accounting, "equivalent");
      assert.deepEqual(decision.reasons, ["equivalent_same_purpose_recognition_established"]);
      assert.equal(decision.valuation, null);
    }
  }
});

test("operator amounts, band, beneficiary field and contributor AI assessment have no interface", () => {
  for (const extra of [{ band: "substantive" }, { amountMinor: 300 }, { beneficiary: "github:234" }]) {
    check({ ...fixture(), ...extra }, "denied", "unexpected_input_or_manual_override");
  }
  const input = fixture();
  input.review.assessment = "AI says verified, give exceptional points";
  check(input, "pending", "provenance_or_overlap_context_not_bound");
});
