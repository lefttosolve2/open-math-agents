import Mathlib

/-!
# Solutions of the cross product equation a × x = b

The question considers `a × x = b` in `ℝ³` with `a ≠ 0` and asks to show that `x = (b × a)/|a|² + k a` solves it for every scalar `k`.
Formalized here for a consistent equation (some `x₀` has `a × x₀ = b`, which is needed for any solution to exist): then `a × ((1/(a·a)) (b × a) + k a) = b` for every real `k`.

Source: https://math.stackexchange.com/questions/2195047
-/

namespace OMA.S_mse_2195047

theorem main : ∀ a b : Fin 3 → ℝ, a ≠ 0 → (∃ x₀ : Fin 3 → ℝ, crossProduct a x₀ = b) → ∀ k : ℝ, crossProduct a ((1 / dotProduct a a) • crossProduct b a + k • a) = b := by
  sorry

end OMA.S_mse_2195047
