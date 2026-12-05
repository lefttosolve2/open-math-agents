import Mathlib

/-!
# e^(C(n, 2)) > n! for n ≥ 2

The question asks to prove `e^(C(n, 2)) > n!` for positive integers `n`.
Formalized for `n ≥ 2`: at `n = 1` both sides equal `1`, so the strict inequality needs `n ≥ 2`.

Source: https://math.stackexchange.com/questions/464959
-/

namespace OMA.S_mse_464959

theorem main : ∀ n : ℕ, 2 ≤ n → (n.factorial : ℝ) < Real.exp (n.choose 2) := by
  sorry

end OMA.S_mse_464959
