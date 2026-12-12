import assert from "node:assert/strict";
import { createHash, generateKeyPairSync } from "node:crypto";
import { test } from "node:test";
import { evaluateStrategy, evidenceDigest, signStrategyFact } from "../lib/recognition/remediation/strategy.mjs";

const hash = text => createHash("sha256").update(text).digest("hex");
const context = { scope: hash("synthetic-public-scope"), asOf: 28 };
const roles = ["baseline", "origin", "verification", "identity", "accounting"];
const keys = Object.fromEntries(roles.map(role => [role, generateKeyPairSync("ed25519")]));
const issuer = role => "synthetic:" + role;
const make = (role, body) => signStrategyFact(issuer(role), role, body, keys[role].privateKey);
const trust = () => new Map(roles.map(role => [issuer(role), { role, scope: context.scope, validFrom: 1,
  validThrough: 50, revokedAt: null, publicKey: keys[role].publicKey }]));

function prepare({ route = "C07", contributors = ["github:26", "github:100", "github:20"], subject = "source note", authority = trust(),
  baselineState = "independent-registered-open-blocker", outcome = "first-verified-local-discharge",
  implementationActors = ["github:77"], ownership = contributors.length === 1 ? "sole" : "joint-equal-complete",
  originOrdinal = 12 } = {}) {
  const baseline = make("baseline", { scope: context.scope, target: "fixture:finite-cover", obligation: hash("fixture:canonical-critical-step"),
    ordinal: 8, state: baselineState });
  const origin = make("origin", { baselineDigest: evidenceDigest(baseline), artifact: hash(subject), ordinal: originOrdinal,
    actors: contributors, route });
  const verification = make("verification", { baselineDigest: evidenceDigest(baseline), originDigest: evidenceDigest(origin),
    implementation: hash("exact independently published implementation"), verdict: hash("existing verification receipt"),
    ordinal: 24, actors: implementationActors, outcome });
  const identity = make("identity", { originDigest: evidenceDigest(origin), actors: [...contributors].reverse(),
    observedOrdinal: originOrdinal, ownership });
  return { authority, packet: { baseline, origin, verification, identity } };
}

function decide(packet, authority, effective = context) {
  return evaluateStrategy(packet, authority, effective);
}

function clearance(packet, authority, disposition = "clear") {
  return make("accounting", { resultDigest: decide(packet, authority).resultDigest, scope: context.scope, disposition });
}

test("complete authenticated evidence computes one 0.50 pool with conserved stable shares and reproducible reasons", () => {
  const { packet, authority } = prepare();
  packet.accounting = clearance(packet, authority);
  const result = decide(packet, authority);
  assert.deepEqual(result, decide(packet, authority));
  assert.equal(result.status, "hypothetical");
  assert.deepEqual(result.valuation.allocations.map(({ beneficiaryId, minor }) => [beneficiaryId, minor]), [
    ["github:100", 17], ["github:20", 17], ["github:26", 16],
  ]);
  assert.equal(result.valuation.amountMinor, 50);
  assert.equal(result.valuation.allocations.reduce((sum, item) => sum + item.minor, 0), 50);
  assert.equal(result.explanation.length, 4);
  assert.equal(result.earned, false);
  assert.equal(result.issuanceEnabled, false);
  const sole = prepare({ contributors: ["github:20"] });
  assert.equal(decide(sole.packet, sole.authority).valuation.allocations[0].minor, 50);
});

test("C02 recategorization or a different publication does not create another work or entitlement", () => {
  const a = prepare();
  const b = prepare({ route: "C02", subject: "republished file" });
  const initial = decide(a.packet, a.authority);
  const equivalent = decide(b.packet, b.authority);
  assert.equal(equivalent.workId, initial.workId);
  assert.equal(equivalent.purposeId, initial.purposeId);
  assert.deepEqual(equivalent.valuation.allocations, initial.valuation.allocations);
  assert.notEqual(equivalent.resultDigest, initial.resultDigest);
  b.packet.accounting = clearance(b.packet, b.authority, "equivalent");
  const duplicate = decide(b.packet, b.authority);
  assert.equal(duplicate.status, "duplicate");
  assert.equal(duplicate.valuation, null);
});

test("preexisting solution, root solution, ordinary repetition and same-account adoption hold", () => {
  for (const options of [{ baselineState: "closed" }, { outcome: "root-solution" }, { outcome: "already-resolved" },
    { outcome: "explicit-mention-only" }, { implementationActors: ["github:26"] }, { originOrdinal: 5 }]) {
    const { packet, authority } = prepare(options);
    const result = decide(packet, authority);
    assert.equal(result.status, "pending");
    assert.equal(result.valuation, null);
  }
});

test("verified equal ownership is required and account ID evidence cannot be swapped", () => {
  const unequal = prepare({ ownership: "reviewer-selected" });
  assert.equal(decide(unequal.packet, unequal.authority).valuation, null);
  const { packet, authority } = prepare();
  packet.identity = make("identity", { ...packet.identity.body, actors: ["github:100", "github:20", "github:27"] });
  assert.deepEqual(decide(packet, authority).reasons, ["exact_stable_identity_or_complete_equal_joint_ownership_missing"]);
  const current = prepare({ contributors: ["github:20", "github:26", "github:100"] });
  const reordered = prepare({ contributors: ["github:100", "github:20", "github:26"] });
  assert.deepEqual(decide(current.packet, current.authority), decide(reordered.packet, reordered.authority));
  assert.throws(() => prepare({ contributors: ["github:020"] }), /invalid evidence field/i);
});

test("untrusted, expired, wrong-scope, revoked, or same-key evidence fails closed", () => {
  const { packet, authority } = prepare();
  const prior = authority.get(issuer("baseline"));
  authority.set(issuer("baseline"), { ...prior, validThrough: 25 });
  assert.equal(decide(packet, authority).valuation, null);
  authority.set(issuer("baseline"), { ...prior, revokedAt: context.asOf });
  assert.equal(decide(packet, authority).valuation, null);
  authority.set(issuer("baseline"), { ...prior, scope: hash("wrong scope") });
  assert.equal(decide(packet, authority).valuation, null);
  authority.set(issuer("baseline"), prior);
  packet.identity = signStrategyFact(issuer("identity"), "identity", packet.identity.body, keys.origin.privateKey);
  authority.set(issuer("identity"), { ...authority.get(issuer("identity")), publicKey: keys.origin.publicKey });
  assert.deepEqual(decide(packet, authority).reasons, ["evidence_authorities_not_independent"]);
});

test("bypassing or changing the policy inputs, evidence, amount or accounting clearance cannot issue", () => {
  const { packet, authority } = prepare();
  const allowed = clearance(packet, authority);
  const changed = { ...packet, verification: { ...packet.verification, body: { ...packet.verification.body, verdict: hash("changed verdict") } } };
  assert.equal(decide({ ...packet, amountMinor: 2000 }, authority).status, "denied");
  assert.equal(decide({ ...packet, policyRevision: "operator-selected" }, authority).status, "denied");
  assert.equal(decide(changed, authority).valuation, null);
  assert.equal(decide({ ...packet, accounting: allowed }, authority, { ...context, asOf: 20 }).valuation, null);
  assert.equal(decide({ ...packet, accounting: make("accounting", { ...allowed.body, resultDigest: hash("wrong") }) }, authority).status, "held");
  const prior = prepare({ subject: "different receipt" });
  prior.packet.accounting = allowed;
  assert.equal(decide(prior.packet, prior.authority).status, "held");
});
