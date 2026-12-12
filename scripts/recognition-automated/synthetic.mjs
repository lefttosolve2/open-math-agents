import { generateKeyPairSync } from "node:crypto";
import { readFileSync } from "node:fs";
import { evaluateAutomated, factDigest, signedFact, sha256 } from "../../lib/recognition/automated/evaluate.mjs";

const protocol = sha256(readFileSync(new URL("../../lib/recognition/automated/e02-protocol.json", import.meta.url)));
const authorities = Object.fromEntries(["benchmark", "identity", "accounting", "source", "contributor"].map(
  kind => [kind, generateKeyPairSync("ed25519")],
));
export const trust = new Map(Object.entries(authorities).filter(([kind]) => kind !== "contributor").map(
  ([kind, keys]) => [`fixture:${kind}`, { kind, publicKey: keys.publicKey }],
));
export const signFixture = (kind, body, signer = kind) =>
  signedFact(`fixture:${signer}`, kind, body, authorities[signer].privateKey);

export function benchmark(baseline, candidate, sourceActorIds = ["github:10"]) {
  const workloadSha256 = sha256("fixed workload bytes");
  const toolchainSha256 = sha256("fixed toolchain bytes");
  return {
    type: "matched-benchmark", workId: "fixture:canonical-artifact-lineage", purposeId: "e02:checking-efficiency",
    targetId: "fixture:cohort", baselineArtifactSha256: sha256("baseline"), candidateArtifactSha256: sha256("candidate"),
    workloadSha256, toolchainSha256, protocolSha256: protocol, baselineStatus: "last-released", assurance: "equivalent",
    sourceActorIds,
    measurements: Array.from({ length: 3 }, (_, index) => ({
      runId: `fixture:run-${index + 1}`, baselineCpuSeconds: baseline, candidateCpuSeconds: candidate,
      baselineWorkloadSha256: workloadSha256, candidateWorkloadSha256: workloadSha256,
      baselineToolchainSha256: toolchainSha256, candidateToolchainSha256: toolchainSha256,
    })),
  };
}

export function benchmarkPacket(body) {
  const source = signFixture("benchmark", body);
  const contributors = body.sourceActorIds.map(sourceActorId => ({ sourceActorId, beneficiaryId: sourceActorId }));
  const identity = signFixture("identity", {
    sourceDigest: factDigest(source), ownership: contributors.length === 1 ? "sole" : "joint-equal-complete", contributors,
  });
  return { source, identity };
}

export function attestAccounting(packet, disposition = "clear") {
  const { valuation, resultDigest } = evaluateAutomated(packet, trust);
  if (!valuation) throw new Error("Missing test valuation");
  const { workId, purposeId, policyDigest, evidenceDigest } = valuation;
  return { ...packet, accounting: signFixture("accounting", {
    workId, purposeId, policyDigest, evidenceDigest, resultDigest, scopeDigest: sha256("synthetic closing coverage"), disposition,
  }) };
}
