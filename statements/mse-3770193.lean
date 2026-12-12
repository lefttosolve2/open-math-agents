import Mathlib

/-!
# A nonempty open subset of R^n does not have measure zero

The question asks to show that a nonempty open `U ⊆ ℝⁿ` does not have measure zero.
Formalized here: Lebesgue measure on `Fin n → ℝ` of a nonempty open set is nonzero.

Source: https://math.stackexchange.com/questions/3770193
-/

namespace OMA.S_mse_3770193

theorem main : ∀ (n : ℕ) (U : Set (Fin n → ℝ)), IsOpen U → U.Nonempty → MeasureTheory.volume U ≠ 0 := by
  sorry

end OMA.S_mse_3770193
