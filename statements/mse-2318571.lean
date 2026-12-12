import Mathlib

/-!
# (1 - 1/2^n)^n ≥ 1/2 for n ≥ 1

The question asks for a proof that `(1 - 1/2^n)^n ≥ 1/2` for `n ≥ 1`.
Formalized here: the inequality in the reals for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2318571
-/

namespace OMA.S_mse_2318571

theorem main : ∀ n : ℕ, 1 ≤ n → 1 / 2 ≤ (1 - 1 / (2 : ℝ) ^ n) ^ n := by
  sorry

end OMA.S_mse_2318571
