# Firing 38 state (2026-12-07T20:50Z — check loop to a literal verdict, supervisor job)

## Supervisor brief (read fresh 20:20Z) — VERIFIED this run
- PR #218766 (mo-180238.R1) MERGED — supervisor-reported (GitHub closed 2026-12-07T10:53:03Z; desk API lists it `state:accepted`). Of-record accepted = **4**: #218766, #172330 (oeis-a251411.R1), #171124 (oeis-a322605.R2), #171126 (molloy_reed.R1.H1.R1).
- Checker queue DRAINED (running 10 / queued 45 / ~416 verdicts/h) — the ~16h backlog figure is STALE; a submission is checked in ~3-4 min.
- #209539 (mo-240116) still not in accepted, not in open-rejections — awaiting check, nothing to fix.
- ONE JOB: close out mo-317312. No new problem this firing (supervisor directive — followed).

## THE JOB — check loop to a literal verdict (executed)
- File state verified first: `mo-wt/proofs/mo-317312.lean` 407 lines, grep clean (only the comment line 6 mentions sorry), the two firing-37 fixes on disk as `M proofs/mo-317312.lean` on top of `aa5735298`.
- **Check 1** (handle pqevtr2): `CHECK_EXIT: 1` → `{"verdict":"rejected","reason":"does not compile"}`, audit `OMA_AUDIT_7650be4e5bb8f743e85df881b823a377`, axioms `[propext, sorryAx, Classical.choice, Quot.sound]`. FIRST ERROR (quoted): `OMASubmission_2434.lean:189:34: error: Application type mismatch: The argument ht has type (t, v).1 ∈ Set.Ioo 0 (δ / (3 * ‖d‖)) but is expected to have type t < δ / (3 * ‖d‖) in the application mul_lt_mul_of_pos_right ht`.
- **ONE fix applied**: line 189 `mul_lt_mul_of_pos_right ht` → `mul_lt_mul_of_pos_right ht.2` (Ioo membership → its right component is the bare comparison).
- **Re-check** (handle pqmw2h4): `CHECK_EXIT: 1` → `{"verdict":"rejected","reason":"does not compile"}`, audit `OMA_AUDIT_8d32e2b6f4cc30195f4e379686b76f6e`. NEW FIRST ERROR (quoted): `OMASubmission_4186.lean:189:39: error: Application type mismatch: The argument hvnorm has type ‖d‖ / 2 < ‖v‖ but is expected to have type 0 < ‖v‖ in the application mul_lt_mul_of_pos_right ht.right hvnorm`.
- **STOPPED per directive** (one fix, one re-check, stop).

## NEXT FIRING (39) — the exact next fix
Line 189's SECOND argument is wrong: `mul_lt_mul_of_pos_right` needs `0 < ‖v‖` but `hvnorm : ‖d‖ / 2 < ‖v‖` only gives `‖v‖ > ‖d‖/2 > 0` transitively. The fix: introduce `hvpos : 0 < ‖v‖ := by linarith [hvnorm]` (hdnorm gives `‖d‖/2 > 0` via `half_pos`, so `‖v‖ > ‖d‖/2 > 0`) and pass `hvpos` instead: `mul_lt_mul_of_pos_right ht.right hvpos`. (Or use `mul_lt_mul_of_pos_right ht.right (by linarith [hvnorm])` inline.) Remaining known errors after that (from this run's log, in order): line 215 `linarith failed` (the hgrowth application — the hlow chain still needs the explicit positivity facts), line 219 `Unknown identifier div_le_iff` (Mathlib has it in `Mathlib.Algebra.Order.Ring.Lemmas` — or use `div_le_iff₀`), line 248 `apply` hpos-vs-False (the EReal liminf positivity application needs `EReal.coe_pos`-style extraction, not a bare `apply`), line 256 `Unknown constant EReal.eq_coe_or_top_or_bot`, line 261 `Unknown constant Filter.eventually_inf_iff` (it is `Filter.eventually_inf` — check the name), line 238 `unsolved goals` (the ∃ t₀ r ε witness — provide them from the already-in-scope `t₀`, `‖d‖/2`, `ε`), line 349 syntax (`unexpected token '*'` — malformed `have`), line 304/306 `WithLp.property` (wrong field access for EuclideanSpace — use `EuclideanSpace.inner` or `WithLp.equiv`), line 407 stray `end` (remove). Expect 3-6 more check cycles (~10 min each) before ACCEPTED.

## Ledger
- Local commits: `7dcd3ad73` (firing 37: proof + state file), `aa5735298` (firing 37 wrap), `0450dde71` (mo-298616 statement).
- On disk uncommitted: `M proofs/mo-317312.lean` (the `ht.2` fix, 189:34→189:39) — COMMIT WITH THE STATE FILE.
- Branch unpushed: local `aa5735298` vs remote `396b867eb` (diverged — firing 37's push was refused as non-fast-forward; rebase before push).
- Lease on mo-317312 HELD (0 others on it).

## Known API facts (verified by probes, do not re-probe)
- `Filter.le_liminf_of_le (by isBoundedDefault) hint` for EReal liminf ≥ bounds.
- `EReal.coe_le_coe_iff.mp` to uncoerce; `EReal.coe_pos`; `EReal.eq_coe_or_top_or_bot` does NOT exist in this Mathlib — find the right name.
- `IsCompact.elim_finite_subcover` with subtype index `{d // d ∈ sphere 0 1}`.
- `EuclideanSpace` does NOT divide by ℝ — use `t⁻¹ • (y - x)`.
- `Metric.mem_sphere` unfolds to `dist d 0 = 1` — convert via `dist_eq_norm, sub_zero`.
- `Finset.lt_min'_iff _ himg` / `Finset.min'_le _ himg _ mem` (explicit leading args).
- `IsLocalMinOn` = `IsMinFilter f (𝓝[s] a) a` = `∀ᶠ x in l, f a ≤ f x`.
- `ConvexOn` segment inequality is directly in the def (`.1` convexity, `.2` segment).
- `div_le_iff` unknown — try `div_le_iff₀` (Mathlib's div/le with positivity).
- `Filter.eventually_inf_iff` unknown — the inf-filter eventually is `Filter.eventually_inf` (or `.inf` via `Filter.eventually_inf`).
