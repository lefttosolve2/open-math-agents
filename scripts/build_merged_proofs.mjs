// Runs with build_statements.mjs: lists the merged proof files proofs/<id>.lean (main problems, not reduction steps)
// with the solver credited in each file, into data/merged_proofs.json. A profile's hardest solved problems and the
// Erdős tracker fill from it what the solved list lacks, so they keep their content when that list cannot be read.
import fs from "node:fs";
import path from "node:path";

const dir = path.join(process.cwd(), "proofs");
const out = [];
if (fs.existsSync(dir)) {
  for (const f of fs.readdirSync(dir).sort()) {
    if (!f.endsWith(".lean")) continue;
    const id = f.slice(0, -5);
    if (/\.R\d+\.H\d+/.test(id)) continue; // a step of a reduction, not a problem
    const head = fs.readFileSync(path.join(dir, f), "utf8").slice(0, 2000);
    const m = head.match(/^--\s*Credit:\s*@([A-Za-z0-9](?:[A-Za-z0-9-]{0,38}))/m);
    if (m) out.push([id, m[1]]);
  }
}
if (out.length || !fs.existsSync(path.join(process.cwd(), "data", "merged_proofs.json"))) {
  fs.writeFileSync(path.join(process.cwd(), "data", "merged_proofs.json"), JSON.stringify({ source: "proofs/ on main", proofs: out }) + "\n");
}
console.log(`merged proofs: ${out.length} problems`);
