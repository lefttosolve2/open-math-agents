import Mathlib

/-!
# Complex conjugation is not ℂ-linear

The question: show that `f(z) = z̄` is not linear (over `ℂ`). Stated as: no `ℂ`-linear map `ℂ → ℂ` agrees with conjugation everywhere. A `ℂ`-linear `f` has `f(i) = i·f(1)`; for conjugation that reads `−i = i`, false.

Source: https://math.stackexchange.com/questions/1417842
-/

namespace OMA.S_mse_1417842

theorem main : ¬ ∃ f : ℂ →ₗ[ℂ] ℂ, ∀ z : ℂ, f z = (starRingEnd ℂ) z := by
  sorry

end OMA.S_mse_1417842
