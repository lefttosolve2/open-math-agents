import Mathlib

/-!
# Bernoulli's inequality

The question asks for a proof that `(1+x)^n ≥ 1 + nx` for all `x > -1`.
Formalized here: for natural `n` and real `x > -1`, `1 + n x ≤ (1 + x)^n`.

Source: https://math.stackexchange.com/questions/44432
-/

namespace OMA.S_mse_44432

theorem main : ∀ (n : ℕ) (x : ℝ), -1 < x → 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  sorry

end OMA.S_mse_44432
