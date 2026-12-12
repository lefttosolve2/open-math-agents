import { createHash, sign, verify } from "node:crypto";
import { readFileSync } from "node:fs";
import { policyBinding as previous } from "../automated/evaluate.mjs";

const bytes = readFileSync(new URL("./policy.json", import.meta.url));
const sha = value => createHash("sha256").update(value).digest("hex");
const policy = JSON.parse(bytes);
const seal = JSON.parse(readFileSync(new URL("./policy.seal.json", import.meta.url)));
const binding = Object.freeze({ policyId: policy.policyId, policyRevision: policy.policyRevision, policyDigest: sha(bytes) });
const rule = policy.amendment;
if (binding.policyDigest !== seal.sha256 || policy.policyRevision !== seal.revision || policy.predecessorPolicyDigest !== previous.policyDigest || policy.mode !== "local-shadow-only"
    || policy.issuanceEnabled !== false || policy.historicalSettlement !== false) {
  throw new Error("Unbound or issuing scoring candidate");
}

const fields = {
  baseline: ["scope", "target", "obligation", "ordinal", "state"],
  origin: ["baselineDigest", "artifact", "ordinal", "actors", "route"],
  verification: ["baselineDigest", "originDigest", "implementation", "verdict", "ordinal", "actors", "outcome"],
  identity: ["originDigest", "observedOrdinal", "actors", "ownership"],
  accounting: ["resultDigest", "scope", "disposition"],
};
const exact = (object, keys) => object !== null && typeof object === "object" && !Array.isArray(object)
  && Object.keys(object).length === keys.length && keys.every(key => Object.hasOwn(object, key));
const hash = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
const id = value => typeof value === "string" && /^[a-z0-9][a-z0-9_.:-]{0,159}$/.test(value);
const actor = value => typeof value === "string" && /^github:[1-9][0-9]{0,19}$/.test(value)
  && BigInt(value.slice(7)) <= 18446744073709551615n;
const ordinal = value => Number.isSafeInteger(value) && value > 0;
const sorted = rows => [...rows].sort();
const actors = rows => Array.isArray(rows) && rows.length >= 1 && rows.length <= 50
  && rows.every(actor) && new Set(rows).size === rows.length;
const equal = (a, b) => a.length === b.length && a.every((value, i) => value === b[i]);

function wire(issuer, role, body) {
  if (!id(issuer) || !Object.hasOwn(fields, role) || !exact(body, fields[role])) throw new Error("Invalid evidence envelope");
  const values = fields[role].map(key => {
    const value = body[key];
    if (key === "actors" && actors(value)) return sorted(value);
    if ((typeof value === "string" && value.length <= 160) || ordinal(value)) return value;
    throw new Error("Invalid evidence field");
  });
  return Buffer.from(JSON.stringify(["lts.c07.verified-fact.v1", issuer, role, ...values]));
}

export function evidenceDigest(receipt) {
  return sha(wire(receipt.issuer, receipt.role, receipt.body));
}

export function signStrategyFact(issuer, role, body, key) {
  return { issuer, role, body, signature: sign(null, wire(issuer, role, body), key).toString("base64") };
}

function authenticated(receipt, role, trust, context) {
  if (!exact(receipt, ["issuer", "role", "body", "signature"]) || receipt.role !== role
      || typeof receipt.signature !== "string" || !/^[A-Za-z0-9+/]{86}==$/.test(receipt.signature)) return false;
  const grant = trust.get(receipt.issuer);
  if (grant?.role !== role || grant.publicKey?.asymmetricKeyType !== "ed25519"
      || grant.scope !== context.scope || !ordinal(grant.validFrom) || !ordinal(grant.validThrough)
      || context.asOf < grant.validFrom || context.asOf > grant.validThrough
      || (grant.revokedAt !== null && (!ordinal(grant.revokedAt) || context.asOf >= grant.revokedAt))) return false;
  try {
    return verify(null, wire(receipt.issuer, role, receipt.body), grant.publicKey, Buffer.from(receipt.signature, "base64"));
  } catch {
    return false;
  }
}

function independent(receipts, trust) {
  const keys = receipts.map(receipt => trust.get(receipt.issuer).publicKey);
  return keys.every((key, index) => keys.slice(0, index).every(previous => !key.equals(previous)));
}

export function evaluateStrategy(packet, trust = new Map(), context) {
  const decision = (status, reasons, data = {}) => ({ ...binding, category: rule.category, status, reasons,
    valuation: null, earned: false, issuanceEnabled: false, ...data });
  if (!packet || typeof packet !== "object" || Array.isArray(packet) || Object.keys(packet).some(key => !Object.hasOwn(fields, key))) {
    return decision("denied", ["unexpected_input_or_manual_override"]);
  }
  if (!exact(context, ["scope", "asOf"]) || !hash(context.scope) || !ordinal(context.asOf)) {
    return decision("pending", ["independent_scope_or_effective_ordinal_missing"]);
  }
  const { baseline, origin, verification, identity, accounting } = packet;
  if (!authenticated(baseline, "baseline", trust, context)) return decision("pending", ["independent_published_baseline_missing"]);
  const b = baseline.body;
  if (!hash(b.scope) || b.scope !== context.scope || !id(b.target) || !hash(b.obligation) || !ordinal(b.ordinal)
      || b.state !== rule.qualifiedBaseline) return decision("pending", ["baseline_does_not_establish_a_registered_open_blocker"]);

  const baseDigest = evidenceDigest(baseline);
  const receipts = [baseline];
  for (const [role, receipt] of [["origin", origin], ["verification", verification], ["identity", identity]]) {
    if (!authenticated(receipt, role, trust, context)) return decision("pending", [role + "_receipt_missing_or_untrusted"]);
    receipts.push(receipt);
  }
  if (!independent(receipts, trust)) return decision("pending", ["evidence_authorities_not_independent"]);
  const sourceDigest = evidenceDigest(origin);
  const o = origin.body;
  const v = verification.body;
  const i = identity.body;
  if (o.baselineDigest !== baseDigest || !hash(o.artifact) || !ordinal(o.ordinal) || o.ordinal <= b.ordinal
      || !actors(o.actors) || !rule.crosswalk.includes(o.route)) return decision("pending", ["original_work_does_not_bind_to_the_prior_blocker"]);
  if (v.baselineDigest !== baseDigest || v.originDigest !== sourceDigest || !hash(v.implementation) || v.implementation === o.artifact
      || !hash(v.verdict) || !ordinal(v.ordinal) || v.ordinal <= o.ordinal || v.ordinal > context.asOf
      || !actors(v.actors) || v.actors.some(id => o.actors.includes(id)) || v.outcome !== rule.qualifiedOutcome) {
    return decision("pending", ["first_independent_verified_local_discharge_not_established"]);
  }
  if (i.originDigest !== sourceDigest || i.observedOrdinal !== o.ordinal || !actors(i.actors)
      || !equal(sorted(i.actors), sorted(o.actors)) || i.ownership !== (i.actors.length === 1 ? "sole" : "joint-equal-complete")) {
    return decision("held", ["exact_stable_identity_or_complete_equal_joint_ownership_missing"]);
  }

  // The obligation is minted by the independent baseline authority and stays the same across scopes and publication routes.
  const workId = "blocker:" + sha(JSON.stringify([b.target, b.obligation]));
  const purposeId = rule.purpose;
  const amountMinor = policy.bands[rule.band];
  const ids = sorted(i.actors);
  const allocations = ids.map((beneficiaryId, index) => ({
    beneficiaryId, entitlementId: sha(JSON.stringify([workId, purposeId, beneficiaryId])),
    minor: Math.floor(amountMinor / ids.length) + Number(index < amountMinor % ids.length),
  }));
  const valuation = { ...binding, ruleId: rule.ruleId, workId, purposeId, band: rule.band, amountMinor,
    evidenceDigest: sha(JSON.stringify(receipts.map(evidenceDigest))), allocations };
  const resultDigest = sha(JSON.stringify(valuation));
  const trace = { workId, purposeId, resultDigest, explanation: [
    "A separately registered unresolved project obligation predates the research artifact.",
    "An independent exact verification receipt binds the first localized discharge to the research.",
    "The proposed Limited pool is shared by stable, independently bound contributors with complete equal ownership.",
    "This candidate only computes a hypothetical amount and cannot issue points.",
  ] };
  if (!authenticated(accounting, "accounting", trust, context) || !independent([...receipts, accounting], trust)
      || accounting.body.scope !== context.scope || accounting.body.resultDigest !== resultDigest) {
    return decision("held", ["exact_same_purpose_accounting_coverage_missing"], { ...trace, valuation });
  }
  if (accounting.body.disposition === "equivalent") {
    return decision("duplicate", ["equivalent_prior_recognition"], trace);
  }
  if (accounting.body.disposition !== "clear") {
    return decision("held", ["same_purpose_accounting_incomplete_or_conflicting"], { ...trace, valuation });
  }
  return decision("hypothetical", ["complete_local_candidate_evidence"], { ...trace, valuation });
}
