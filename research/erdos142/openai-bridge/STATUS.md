# Status — 2026-11-28 (America/Chicago)

Record update for the OpenAI Lean bridge of `Erdos142.erdos_142.variants.lower`. Times are America/Chicago (CST, UTC-6). Verified with `gh` and `git log` on `upstream/main` this evening.

## Our PRs (mucoucah)
- #45962 (this archive, `research/erdos142/openai-bridge/`) — opened 4:50:16 PM; `test.yml` success, https://github.com/lefttosolve2/open-math-agents/actions/runs/46198634560
- #45973 (`proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.lean`) — opened 4:50:27 PM; check-proof lint rejected (forbidden `axioms`/`#print`, import/`OMA.solution` shape). Run: https://github.com/lefttosolve2/open-math-agents/actions/runs/46198650453
- #46648 (`proofs/...R2.H1.R1.H2.R1.H1.R4.H2.lean`) — opened 5:09:39 PM; check SUCCESS, https://github.com/lefttosolve2/open-math-agents/actions/runs/46200228877
- #46953 (`proofs/...R1.H2.R1.H1.R1.H1.R4.H2.lean`) — opened 5:16:35 PM; check SUCCESS, https://github.com/lefttosolve2/open-math-agents/actions/runs/46200804451
- #50154 (`reductions/...R1.H2.R1.H1.R3.H1.R4.lean`) — opened 6:25:51 PM; GitHub `check` still pending, https://github.com/lefttosolve2/open-math-agents/actions/runs/46206346134. A local check reported accepted (PC check fell back after 1200 s, local rc=0, `verdict.json` accepted); that is a local check only, not a GitHub verdict.
- Reductions merged after 4:55 PM: #42758 (`...R1.H2.R2.H1.R4`, 5:02:45 PM), #43112 (`...R2.H1.R1.H2.R2.H3.R5`, 5:12:20 PM), #43689 (`...R1.H2.R1.H1.R4.H1.R3`, 5:27:08 PM), #43909 (`...R1.H2.R1.H1.R4.H2.R3`, 5:31:08 PM).

## Other 142.lower activity
- `git log` on `upstream/main` shows 313 commits whose subject mentions `Erdos142.erdos_142.variants.lower` since 4:55 PM; too many to list. GitHub issue search for this prefix is incomplete, so that count is from git, not from a `gh` search page.
- The two reductions #45205 (`...R4.H1.R6`) and #45211 (`...R4.H1.R7`) were opened at 4:29:06 PM and 4:29:15 PM, not merged then. They merged at 6:06:29 PM and 6:06:38 PM. Separately, #41140 (`...R1.H2.R1.H1.R2.H1.R1`) did merge at 4:29:13 PM.

## Twin classes (narrow)
Rebuilt from merged reductions on current `upstream/main`: 10 nodes share the `R1.H2.R1.H1.R3.H1` statement, 10 share `R3.H2`. In those two classes only, every remaining node has an open or merged PR (title match on the node or a child `.R*`). Other 142 statement-twin classes were not re-checked.

## Closure sizes (our split analysis)
Measured declaration closures, recorded in `astra_k4/split_plan.md` §11 (from `closure_exact.tsv` / `cos_closure/edges.tsv`; raw bytes also in `oai_work/cos_closure/closize.tsv`): `exists_initial_relative_absolute_rule` about 9.7 MB (9,727 KiB recorded; 10,011,263 bytes in closize.tsv) and `VectorPolynomial.exists_relativePatch_scalarBase_fin_power` about 20 MB (20,253 KiB recorded; 20,860,515 bytes). Both are far above the 512 KiB single-file limit, so `...R3.H1.R1.H1` / `...R3.H1.R1.H2` and the leaves under #50154 cannot go in as single files.

## PC recheck
A PC rebuild of this project (Lean v4.34.1, Mathlib d13f23b) in `~/lts_work/astra_k4/oai_work/proj` is still pending. Last note on the box (RULES.md, 6:18 PM): `lake build OAI Bridge` was resumed; no later completion log was found here.
