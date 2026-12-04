import Mathlib

/-!
# quasi-Banach function spaces are subspace of $L_p$

Source: https://mathoverflow.net/questions/419577
Credit: @marcusbuffett

A weighted (L^1) with strictly positive density is a Banach lattice of
Lebesgue-measurable functions modulo the same null sets. We use this
interpretation of a quasi-Banach lattice, as in the last sentence of the post.
-/

namespace OMA.S_mo_419577

open MeasureTheory Set

/-- Lebesgue measure on the unit interval. The endpoint at zero is null. -/
noncomputable def unitVolume : Measure ℝ := volume.restrict (Ioc 0 1)

theorem main :
    ∃ (ν : Measure ℝ) (f : ℝ → ℝ),
      ν ≪ unitVolume ∧ unitVolume ≪ ν ∧ MemLp f 1 ν ∧
      ∀ p : ℝ, 0 < p → ¬ MemLp f (ENNReal.ofReal p) unitVolume := by
  sorry

end OMA.S_mo_419577
