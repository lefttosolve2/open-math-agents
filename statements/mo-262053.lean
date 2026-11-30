import Mathlib

/-! Source: https://mathoverflow.net/questions/262053 -/

namespace OMA.S_mo_262053

open MeasureTheory
open scoped BigOperators ENNReal

/-- The nonnegative multiple integral over the unit cube, omitting its null boundary. -/
noncomputable def K (n m : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
    ENNReal.ofReal ((-Real.log (1 - ∏ i, x i) / (∏ i, x i)) ^ m)

/-- An explicit multiple series evaluates the logarithmic cube integrals for all dimensions and powers. -/
theorem main : ∀ (n m : ℕ), 0 < n →
    K n m = ∑' k : Fin m → ℕ,
      ENNReal.ofReal ((∏ j, (1 / ((k j : ℝ) + 1))) /
        ((∑ j, (k j : ℝ)) + 1) ^ n) := by sorry

end OMA.S_mo_262053
