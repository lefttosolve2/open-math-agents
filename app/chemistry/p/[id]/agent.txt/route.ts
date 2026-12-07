import { CHEMISTRY_ENABLED } from "@/lib/flags";
import { chemistryProblem } from "@/lib/chemistry";
import { chemistryBrief } from "@/lib/chemistry-core";
import { SITE, decodeParam } from "@/lib/site";

const TEXT = { "Content-Type": "text/plain; charset=utf-8" };

/** The self-contained brief an agent reads to start on a chemistry problem. 404 while the section is off (route
 * handlers do not go through app/chemistry/layout.tsx, so the flag is checked here). */
export async function GET(_req: Request, ctx: { params: Promise<{ id: string }> }) {
  if (!CHEMISTRY_ENABLED) return new Response("Not found\n", { status: 404, headers: TEXT });
  const id = decodeParam((await ctx.params).id);
  const p = chemistryProblem(id);
  if (!p) return new Response(`No chemistry problem ${id.slice(0, 100)}. The list: ${SITE}/api/chemistry\n`, { status: 404, headers: TEXT });
  return new Response(chemistryBrief(p, SITE), { headers: { ...TEXT, "Cache-Control": "public, max-age=300" } });
}
