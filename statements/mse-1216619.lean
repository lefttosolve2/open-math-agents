import Mathlib

/-!
# The rings ℝ and ℝ[X] are not isomorphic

The question: why are the rings `ℝ` and `ℝ[x]` not isomorphic? Every nonzero element of `ℝ` is a unit. If `e : ℝ ≃ ℝ[X]` were a ring isomorphism, `e⁻¹(X)` would be nonzero, hence a unit, so `X = e(e⁻¹(X))` would be a unit in `ℝ[X]`, which it is not.

Source: https://math.stackexchange.com/questions/1216619
-/

namespace OMA.S_mse_1216619

theorem main : ¬ Nonempty (ℝ ≃+* Polynomial ℝ) := by
  sorry

end OMA.S_mse_1216619
