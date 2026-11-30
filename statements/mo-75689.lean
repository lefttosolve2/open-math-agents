import Mathlib

/-!
# Uniform probability for Hausdorff measure

https://mathoverflow.net/questions/75689

The first question asks when a set of positive Hausdorff mass admits a uniform
sample. A law proportional to its intrinsic Hausdorff measure exists uniquely
precisely at finite mass. Its law in the ambient space is the same multiple of
Hausdorff measure restricted to the set.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_75689

theorem main : ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) (d : ℝ),
    0 ≤ d → 0 < μH[d] K →
    ((∃! ν : Measure K, IsProbabilityMeasure ν ∧ ∃ c : ℝ≥0∞,
        ν = c • μH[d] ∧ ν.map ((↑) : K → EuclideanSpace ℝ (Fin n)) = c • (μH[d].restrict K))
      ↔ μH[d] K < ∞) := by
  sorry

end OMA.S_mo_75689
