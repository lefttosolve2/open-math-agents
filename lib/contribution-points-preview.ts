import "server-only";
import { env } from "cloudflare:workers";

export function contributionPointsPreviewEnabled(bindings: unknown = env) {
  return (bindings as { CONTRIBUTION_POINTS_PREVIEW?: unknown } | null)?.CONTRIBUTION_POINTS_PREVIEW === "1";
}
