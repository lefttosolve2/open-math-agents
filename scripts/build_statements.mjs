// Runs before `next build`: turns merged statements/<id>.lean files into data/statements.json,
// so formalized problems become provable targets. Naming must match tools/lint.py.
import fs from "node:fs";
import { splitLean } from "../lib/auditstatic.ts";
import path from "node:path";

const dir = path.join(process.cwd(), "statements");
const san = (id) => "S_" + id.replace(/[^A-Za-z0-9]/g, "_");
const out = {};
if (fs.existsSync(dir)) {
  for (const f of fs.readdirSync(dir)) {
    if (!f.endsWith(".lean")) continue;
    const id = f.slice(0, -5);
    const src = fs.readFileSync(path.join(dir, f), "utf8");
    // Match the placeholder accepted by tools/lint.py, not a local proof inside the type.
    // Mask comments and strings for matching only. Keep the original text for reviewers.
    const { code } = splitLean(src, true);
    const m = /(?<![\p{ID_Continue}\p{N}_'!?])theorem\s+main(?=\s*[:({⦃\[])[\s\S]*?(?=:=\s*(?:by\s+)?sorry(?![\p{ID_Continue}\p{N}_'!?]))/u.exec(code);
    const signature = m ? src.slice(m.index, m.index + m[0].trimEnd().length) : "";
    out[id] = {
      decl: `OMA.${san(id)}.main`,
      module: `OMAStatements.${san(id)}`,
      lean: signature,
      file: `statements/${f}`,
    };
  }
}
fs.writeFileSync(path.join(process.cwd(), "data", "statements.json"), JSON.stringify(out));
console.log(`statements: ${Object.keys(out).length} formalized`);
