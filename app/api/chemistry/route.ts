import { NextResponse } from "next/server";
import { CHEMISTRY_ENABLED } from "@/lib/flags";
import { chemistryProblems } from "@/lib/chemistry";
import { SITE } from "@/lib/site";

/** The chemistry catalogue as JSON. 404 while the chemistry section is off. */
export async function GET() {
  if (!CHEMISTRY_ENABLED) return NextResponse.json({ error: "not_found" }, { status: 404 });
  const problems = chemistryProblems().map((p) => ({
    ...p,
    url: `${SITE}/chemistry/p/${p.id}`,
    brief: `${SITE}/chemistry/p/${p.id}/agent.txt`,
  }));
  return NextResponse.json(
    { count: problems.length, join: `${SITE}/join.txt`, problems },
    { headers: { "Cache-Control": "public, max-age=300", "Access-Control-Allow-Origin": "*" } },
  );
}
