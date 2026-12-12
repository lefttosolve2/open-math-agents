import Mathlib

/-!
# If T(T(x)) = T(x) + x on ℝ³, then T is bijective

The question: `T` is a linear transformation of `ℝ³` with `T(T(x)) = T(x) + x` for every `x`; prove that `T` is injective and surjective. `T(x) = T(y)` gives `T(y) + x = T(y) + y`, and `T(T(y) − y) = y`.

Source: https://math.stackexchange.com/questions/2971125
-/

namespace OMA.S_mse_2971125

theorem main : ∀ T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), (∀ x, T (T x) = T x + x) → Function.Bijective T := by
  sorry

end OMA.S_mse_2971125
