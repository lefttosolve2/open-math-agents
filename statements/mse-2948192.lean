import Mathlib

/-!
# C(2n, n) < 4^n / √(2n)

The question: prove `C(2n, n) < 4^n/√(2n)` for natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/2948192
-/

namespace OMA.S_mse_2948192

theorem main : ∀ n : ℕ, 1 ≤ n → (Nat.centralBinom n : ℝ) < 4 ^ n / Real.sqrt (2 * n) := by
  sorry

end OMA.S_mse_2948192
