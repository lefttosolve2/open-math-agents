import Mathlib

/-!
# If any two nonzero elements of an integral domain are associates, it is a field

The question: if any two nonzero elements of an integral domain `R` are associates, prove that `R` is a field. Every `a ≠ 0` is associate to `1`, so `a = u` for a unit `u`, hence `a` is invertible.

Source: https://math.stackexchange.com/questions/1692557
-/

namespace OMA.S_mse_1692557

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R], (∀ a b : R, a ≠ 0 → b ≠ 0 → Associated a b) → IsField R := by
  sorry

end OMA.S_mse_1692557
