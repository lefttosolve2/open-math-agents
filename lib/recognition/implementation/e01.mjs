import { createHash } from "node:crypto";

const digest = value => typeof value === "string" && /^[a-f0-9]{64}$/u.test(value);
const oid = value => typeof value === "string" && /^[a-f0-9]{40}$/u.test(value);
const positiveInt = value => Number.isSafeInteger(value) && value > 0;
const sequence = value => Number.isSafeInteger(value) && value >= 0;
const keyOf = value => createHash("sha256").update(JSON.stringify(value)).digest("hex");
const gate = (baseline, candidate) => BigInt(candidate) * 100n <= BigInt(baseline) * 95n && baseline - candidate >= 20;

function result(fields) {
  return { ...fields, amountMinor: null, allocations: [], earned: false, issuanceEnabled: false };
}

// Repository facts are normalized by the authenticated read adapter. This prototype
// has no feed, signer, persistence or writer, and never accepts a rate or band.
export function e01AcceptedRelease(evidence) {
  const { pr, artifact, publication, verification } = evidence ?? {};
  if (publication?.status !== "verified" || publication.historyRelation !== "first_parent" ||
      verification?.status !== "accepted" || !oid(pr?.head) || !oid(publication.landed) ||
      !oid(publication.firstParent) || !digest(artifact?.sha256) ||
      !digest(publication.priorArtifact?.sha256) ||
      !/^proofs\/[a-zA-Z0-9_.-]+\.lean$/u.test(artifact.path) || !verification.problem ||
      artifact.path !== `proofs/${verification.problem}.lean`) return null;
  return {
    targetId: verification.problem, submittedHead: pr.head, landing: publication.landed,
    firstParent: publication.firstParent, candidateDigest: artifact.sha256, incumbentDigest: publication.priorArtifact.sha256,
  };
}

function normalizeRelease(row, scope) {
  const proof = e01AcceptedRelease(row?.repositoryEvidence);
  const count = row?.measurement;
  if (!proof || proof.targetId !== scope.targetId || row.statementDigest !== scope.statementDigest ||
      count?.metricDigest !== scope.metricDigest || count.incumbentDigest !== proof.incumbentDigest ||
      count.candidateDigest !== proof.candidateDigest || !positiveInt(row.position) ||
      !positiveInt(count.incumbentChars) || !positiveInt(count.candidateChars) ||
      !["shorter", "maintenance"].includes(row.kind)) return null;
  return { ...proof, position: row.position, kind: row.kind, incumbentChars: count.incumbentChars, candidateChars: count.candidateChars };
}

// Only an independently complete, immutable target sequence can establish the
// earlier low-water mark. The scope includes the exact statement and metric.
export function assessE01Window(window, prior = {}) {
  const { scope, checkpoint, through, releases } = window ?? {};
  const hold = reason => result({ status: "pending", reason, improvements: [] });
  if (!scope?.targetId || !digest(scope.statementDigest) || !digest(scope.metricDigest) ||
      checkpoint?.coverage !== "complete" || !digest(checkpoint.incumbentDigest) ||
      !sequence(checkpoint.position) || !sequence(through) || through < checkpoint.position ||
      !positiveInt(checkpoint.incumbentChars) || !positiveInt(checkpoint.bestPriorChars) ||
      checkpoint.bestPriorChars > checkpoint.incumbentChars || !Array.isArray(releases)) {
    return hold("incomplete_comparable_release_history");
  }

  const scopeKey = keyOf(["proof-improvement", scope.targetId, scope.statementDigest]);
  const byPosition = new Map();
  for (const raw of releases) {
    const row = normalizeRelease(raw, scope);
    if (!row || row.position <= checkpoint.position || row.position > through) return hold("unbound_release_evidence");
    const existing = byPosition.get(row.position);
    if (existing && keyOf(existing) !== keyOf(row)) return hold("conflicting_release_position");
    byPosition.set(row.position, row);
  }
  if (byPosition.size !== through - checkpoint.position) return hold("release_sequence_incomplete");

  const scopedAwards = Array.isArray(prior?.awards) ? prior.awards.filter(receipt => receipt?.scopeKey === scopeKey &&
    ["E01", "E02"].includes(receipt.category) && receipt.status === "settled") : [];
  const coverageKnown = Array.isArray(prior?.awards) && prior.coverage === "complete" &&
    prior.scopeKey === scopeKey && prior.through === through;
  const improvements = [];
  const knownLengths = new Map([[checkpoint.incumbentDigest, checkpoint.incumbentChars]]);
  const landings = new Set();
  let incumbent = checkpoint.incumbentDigest;
  let incumbentChars = checkpoint.incumbentChars;
  let best = checkpoint.bestPriorChars;
  const initialBest = best;
  for (const row of [...byPosition.values()].sort((a, b) => a.position - b.position)) {
    const seenLength = knownLengths.get(row.candidateDigest);
    if (row.incumbentDigest !== incumbent || row.incumbentChars !== incumbentChars ||
        (seenLength !== undefined && seenLength !== row.candidateChars) || landings.has(row.landing)) {
      return hold("conflicting_incumbent_or_artifact");
    }
    if (row.kind === "shorter" && !gate(incumbentChars, row.candidateChars)) return hold("legacy_length_gate_not_met");
    landings.add(row.landing);
    knownLengths.set(row.candidateDigest, row.candidateChars);
    incumbent = row.candidateDigest;
    incumbentChars = row.candidateChars;
    const incrementalChars = Math.max(best - incumbentChars, 0);
    best = Math.min(best, incumbentChars);
    const benefit = incrementalChars > 0 && row.kind === "shorter";
    const equivalent = scopedAwards.some(award => award.candidateDigest === incumbent && award.effect === "equivalent");
    const possibleOverlap = scopedAwards.some(award => award.effect !== "distinct" && !(
      award.candidateDigest === incumbent && award.effect === "equivalent"
    ));
    improvements.push({
      landing: row.landing, candidateDigest: incumbent, lexicalIncrementChars: incrementalChars,
      status: !benefit ? "no_new_shortest_proof_basis"
        : equivalent ? "equivalent_existing_award"
        : coverageKnown && !possibleOverlap ? "valuation_rule_unavailable" : "same_purpose_accounting_unresolved",
    });
  }
  return result({ status: "measured", scopeKey, improvements, bestComparableChars: best, cumulativeLexicalChars: initialBest - best });
}
