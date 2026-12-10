import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2
import Mathlib

/-!
# Step `ReedOmegaDeltaChi…R2.H2.R1`: split off the small-χ regime `χ ≤ 2`

`H2` of that reduction is the **complementary case** of Reed's ωΔχ conjecture:

    ∀ {V : Type} (G : SimpleGraph V), G.ecliqueNum < G.chromaticNumber →
      2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

where round 664 handled the sibling `H1` under the opposite hypothesis `χ ≤ ωΔ`. The split here is at
`G.chromaticNumber ≤ 2` versus `2 < G.chromaticNumber`:

* `H1` — `χ ≤ 2`: combined with the hypothesis `ωΔ < χ`, this forces `ωΔ ≤ 1`, so the graph has clique number at most one
  and is 2-colourable. The bound becomes `2χ ≤ ωΔ + Δmax + 2` with both `χ` and `ωΔ` tiny, so the inequality reduces to a
  statement about `Δmax` alone — a **small-parameter** case where the structure is nearly bipartite.
* `H2` — `2 < χ`: the graph needs at least three colours and has a clique of size at least `ωΔ ≥ 2`. This is the regime
  where both sides of the inequality are genuinely large and the relation between colouring number, clique number and
  maximum degree is doing real work.

The threshold differs from round 664's (`χ ≤ 1`) because the hypothesis differs: under `ωΔ < χ` the natural cut is where
the colouring number stops being that of a nearly-bipartite graph, whereas under `χ ≤ ωΔ` the natural cut was where the
graph stops being edgeless. Using the same threshold for both would have produced a branch irrelevant to each hypothesis.

**Rules checked before writing:** parent declares `namespace OMA.R_ReedOmegaDeltaChi_…_R2`; no `open` line needed
(`G.…` names are fully qualified); the axis is decidable and involves no witness (round 509); no existential constant
(round 582/594); no `let` (round 486); both branches reachable.

**Round 664's `omega` lesson applied pre-emptively:** `chromaticNumber` is `ℕ∞`, so the negated comparison is closed with
`not_le.mp h` rather than `by omega` — the fix that round required after a failed check.
-/

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2.R1 of step
-- ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H2
-- Credit: @thread3d

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1

/-- The small-χ regime `χ ≤ 2`, where `ωΔ ≤ 1`. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.chromaticNumber ≤ 2 → G.ecliqueNum < G.chromaticNumber →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

/-- The regime `2 < χ`. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), 2 < G.chromaticNumber → G.ecliqueNum < G.chromaticNumber →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

theorem main : H1 → H2 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2.H2 := by
  intro h1 h2 V G hclique
  by_cases h : G.chromaticNumber ≤ 2
  · exact h1 G h hclique
  · exact h2 G (not_le.mp h) hclique

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H2_R1
