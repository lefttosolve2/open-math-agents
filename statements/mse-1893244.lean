import Mathlib

/-!
# (1 − 1/n)ⁿ ≤ 1/e ≤ (1 − 1/n)^{n−1}

The question asks how to show `(1 − 1/n)ⁿ ≤ 1/e ≤ (1 − 1/n)^{n−1}`.
Formalized here for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1893244
-/

namespace OMA.S_mse_1893244

theorem main : ∀ n : ℕ, 1 ≤ n → (1 - 1 / (n : ℝ)) ^ n ≤ 1 / Real.exp 1 ∧ 1 / Real.exp 1 ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  sorry

end OMA.S_mse_1893244
