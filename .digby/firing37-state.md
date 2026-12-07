# Firing 37 state (2026-12-07T19:3xZ, run budget 768 min — wrapped at cadence)

## Probes (fresh this run, quoted)
- SEARCH_EXIT: 0 — `{"total_count":7}`: 218766/209539/193100/190990 open; **172330 (merged_at 2026-12-05T02:29:37Z), 171126 (01:43:04Z), 171124 (01:43:05Z) — merged count 3**.
- PENDING asOf 2026-12-07T06:12:25.270Z — 3 submissions `state:"accepted"` ("merged and credited").
- REJECT_EXIT: 0 — `{"handle":"pasta-paul","asOf":"2026-12-07T06:12:25.270Z","total":0,"submissions":[]}`.
- PR #218766 `{"head_ref":"oma/mo-180238.R1-pasta-paul","merged_at":null,"number":218766,"state":"open"}` (PRVIEW_EXIT: 0).
- PR #209539 `{"head_ref":"oma/mo-240116-pasta-paul","merged_at":null,"number":209539,"state":"open"}` (PRVIEW_EXIT: 0).

## Deal cycle this firing (6 deals, all released with receipts)
1. mo-374033 (deal 930414cc) — contested (our own PR #195410 open on it) → released `{"ok":true}`.
2. mo-507389 (lease 96e3f8a9) — contested: competing open PR #182562 (alptezbasaran batch, 3 files incl. mo-507389) + statement on upstream main `7363ad3d…` → released `{"ok":true}`.
3. arxiv-2309.16252 (lease 22b6353e) — contested: 6 open PRs incl. our own #190990 → released `{"ok":true}`.
4. PoincareConjecture smooth_known_cases (lease afc18ded) — walled (sibling theorems all sorry upstream; classification machinery absent) → DEAD END note id 1687997 + released `{"ok":true}`.
5. mo-374033 again (lease 6c8670a4) — re-dealt, contested → released `{"ok":true}`.
6. **mo-317312 — THE UNIT (31 pts, statement on upstream main `4ad845db…`, lease HELD, 0 others on it).**

## Batch hang root-caused and fixed
`tools/oma.sh next` hung ~15 min twice: `batch_auto_send` was pushing the stale batch (mo-180238.R1, already filed via PR #218766) to branch `oma/batch-20261207-012138-4bf7` — the push never landed (ls-remote shows only the two older batches). Fixed: removed `.oma/batch/sending.tsv` + the stale file blob. Workaround for a hung deal: `timeout 120 tools/oma.sh next` + direct `curl -sS -m 30 "$SITE/api/desk/next?..."`.

## THE PROOF (mo-317312) — state at wrap
`mo-wt/proofs/mo-317312.lean` — 3 parts:
- Part 1 (`mo317312_globalMin_of_localMinOn` + `mo317312_localMinOn_of_subdiff`) — WRITTEN.
- Part 2 (`mo317312_secondSubderiv_nonneg`) — WRITTEN.
- Part 3 → (`mo317312_subdiff_pos_of_growth`) — WRITTEN.
- Part 3 ← (`mo317312_growth_of_subdiff_pos`) — WRITTEN (finite-subcover uniformity + min over the finite set + EReal uncoercion), applied from the coder's probe-verified draft.
- Final `OMA.solution` assembles all four.

### Check history (direct `tools/check.sh` runs — `oma.sh check` resolves the STATEMENT, not the proof)
- Run 1 (pnfq82265/pnp6zw270): verdict `{"file":"proofs/mo-317312.lean",...,"verdict":"rejected","reason":"does not compile"}` — `linarith failed to find a contradiction` at line 194 (`hlow`: the squared inequality `‖v‖² ≥ (‖d‖/2)²` needed as an explicit hypothesis).
- Fix 1 applied (h5sq added) → still failed (same nlinarith, needs the 3-way product expansion).
- Fix 2 applied (deterministic algebra: `mul_pow` + `mul_le_mul_of_nonneg_right` + `mul_le_mul_of_nonneg_left` + `ring` rewrites) — checked (po6j56276): **line 194 FIXED**, next errors:
  - line 196:24 `No goals to be solved` — `h1 : (t * ‖v‖) ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by rw [mul_pow]; exact mul_comm _ _`: the `rw [mul_pow]` ALREADY closes the goal; drop the `exact`.
  - line 206:8 `linarith failed to find a contradiction` — the `hclose` step: goal `t * ‖v‖ < δ` from `t < δ/(3‖d‖)`, `‖v‖ < ‖d‖ + ‖d‖/2`, `0 < ‖d‖`. The needed chain: `t * ‖v‖ < (δ/(3‖d‖)) * (3‖d‖/2) = δ/2 < δ`. Provide the intermediate: `have hmul : t * ‖v‖ < (δ / (3 * ‖d‖)) * (‖d‖ + ‖d‖ / 2) := mul_lt_mul_of_pos_left h3 ht₀pos` then `nlinarith` on `ht₀` + `hdnorm`. (Verify the exact `mul_lt_mul_of_pos_left` argument order with a probe if it fails.)

## NEXT FIRING (38) — the exact next step
1. `cd mo-wt && OMA_FC=$PWD/.oma/formal-conjectures timeout 1500 tools/check.sh proofs/mo-317312.lean .oma/verdict.json` (NOT `oma.sh check` — it resolves the statement). Read `.oma/verdict.json`.
2. On compile error: fix the FIRST error, re-run (expect 3-10 iterations; each 5-15 min).
3. On `{"verdict":"accepted",...}` with axiom list `[propext, Classical.choice, Quot.sound]` (NO sorryAx): grep the file for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `run_cmd`, `"` — all absent — then commit + push to a FRESH branch `oma/mo-317312-pasta-paul` and `gh pr create` (cap 3, fork-qualified head `pasta-paul:oma/mo-317312-pasta-paul` if attempt 1 faults).
4. Poll PR #218766 and #209539 verdicts (on REJECTED fix the same file and push to the SAME PR).
5. Re-file todo 69326d20 with receipts.

## Known API facts (verified by probes, do not re-probe)
- `Filter.le_liminf_of_le (by isBoundedDefault) hint` for EReal liminf ≥ bounds.
- `EReal.coe_le_coe_iff.mp` to uncoerce; `EReal.coe_pos`, `EReal.eq_coe_or_top_or_bot`.
- `IsCompact.elim_finite_subcover` with subtype index `{d // d ∈ sphere 0 1}`.
- `EuclideanSpace` does NOT divide by ℝ — use `t⁻¹ • (y - x)`.
- `Metric.mem_sphere` unfolds to `dist d 0 = 1` — convert via `dist_eq_norm, sub_zero`.
- `Finset.lt_min'_iff _ himg` / `Finset.min'_le _ himg _ mem` (explicit leading args).
- `IsLocalMinOn` = `IsMinFilter f (𝓝[s] a) a` = `∀ᶠ x in l, f a ≤ f x`.
- `ConvexOn` segment inequality is directly in the def (`.1` convexity, `.2` segment).
