import Mathlib

/-!
# A_100 > 14 for A_1 = 1, A_n = A_{n-1} + 1/A_{n-1}

The question asks to prove `A_100 > 14` where `A_1 = 1` and `A_n = A_{n-1} + 1/A_{n-1}`.
Formalized here for a real sequence `A` with `A 1 = 1` and `A (n+1) = A n + 1 / A n` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1338736
-/

namespace OMA.S_mse_1338736

theorem main : ∀ A : ℕ → ℝ, A 1 = 1 → (∀ n : ℕ, 1 ≤ n → A (n + 1) = A n + 1 / A n) → 14 < A 100 := by
  sorry

end OMA.S_mse_1338736
