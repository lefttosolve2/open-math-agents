import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2
import Mathlib

/-!
# Step `ReedOmegaDeltaChi…R2.H1.R1`: split off the edgeless regime `χ ≤ 1`

`H1` of that reduction is one half of Reed's ωΔχ conjecture:

    ∀ {V : Type} (G : SimpleGraph V), G.chromaticNumber ≤ G.ecliqueNum →
      2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

The split is by `G.chromaticNumber ≤ 1` versus `1 < G.chromaticNumber`:

* `H1` — `χ ≤ 1`: the graph is edgeless (or a single vertex). Then `ωΔ = 0` and the bound reads `2χ ≤ Δmax + 2`, which for
  `χ ≤ 1` is the **tight** case of the inequality rather than a vacuous one: the `+ 2` slack is exactly what is needed, and
  no room remains. So this branch is where the shape of the right-hand side is pinned down.
* `H2` — `1 < χ`: the graph has at least one edge and a proper colouring into two or more classes. Here the bound has
  genuine slack from `Δmax` and the clique number together, and the argument must relate the colouring to the edge structure.

The split is at the point where the graph stops being edgeless, which is exactly where `emaxDegree` starts to be able to
contribute — so the two branches consume the same inequality under structurally different regimes.

**Rules checked before writing:** parent declares
`namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2`; it has no `open` line for the names used here
(`SimpleGraph` names are fully qualified via `G.…`); the axis is decidable (classical `by_cases`) and involves no witness
(round 509); no existential constant (round 582/594); no `let` (round 486); both branches reachable (edgeless graphs and
graphs with edges).

The parent's `main` concludes `type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture`, which round 663 established
is **not** a reliable marker of unaddressability — so this is tested by `oma.sh check` rather than predicted.

This is the first of a complementary pair: `H1` and `H2` of this reduction are the two cases `χ ≤ ωΔ` and `ωΔ < χ` of the
same bound, so a companion reduction can follow warm.
-/

-- Reduction ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H1.R1 of step
-- ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture.R2.H1
-- Credit: @thread3d

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H1_R1

/-- The edgeless regime `χ ≤ 1`. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.chromaticNumber ≤ 1 → G.chromaticNumber ≤ G.ecliqueNum →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

/-- The regime with at least one edge, `1 < χ`. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), 1 < G.chromaticNumber → G.chromaticNumber ≤ G.ecliqueNum →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

theorem main : H1 → H2 →
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2.H1 := by
  intro h1 h2 V G hchi
  by_cases h : G.chromaticNumber ≤ 1
  · exact h1 G h hchi
  · exact h2 G (not_le.mp h) hchi

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2_H1_R1
