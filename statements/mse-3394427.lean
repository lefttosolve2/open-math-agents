import Mathlib

/-!
# n³/3 < 3n − 3 holds for n = 2 and for no other natural n

The question asks to prove that the inequality `n³/3 < 3n − 3` holds for `n = 2` and fails for all other `n ∈ ℕ`.
Formalized here with real arithmetic, `ℕ` including `0`.

Source: https://math.stackexchange.com/questions/3394427
-/

namespace OMA.S_mse_3394427

theorem main : ∀ n : ℕ, ((n : ℝ) ^ 3 / 3 < 3 * n - 3 ↔ n = 2) := by
  sorry

end OMA.S_mse_3394427
