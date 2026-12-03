import Mathlib

/-!
# Bernoulli's inequality (1+x)^n >= 1 + nx for x >= -1

The question asks for a proof that `(1 + x)^n ≥ 1 + nx` for `x ≥ -1` and every `n ≥ 1`.
Formalized here: that inequality for real `x ≥ -1` and every natural `n`.

Source: https://math.stackexchange.com/questions/670355
-/

namespace OMA.S_mse_670355

theorem main : ∀ x : ℝ, -1 ≤ x → ∀ n : ℕ, 1 + n * x ≤ (1 + x) ^ n := by
  sorry

end OMA.S_mse_670355
