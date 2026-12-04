import Mathlib

/-!
# 9 divides 4^n - 3n - 1

The question asks to prove that `9 ∣ 4^n - 3n - 1` for every natural number `n` (by a method other than induction; the statement is the same).
Formalized here for natural `n` (where `3n + 1 ≤ 4^n`, so the subtraction is exact).

Source: https://math.stackexchange.com/questions/2237441
-/

namespace OMA.S_mse_2237441

theorem main : ∀ n : ℕ, 9 ∣ 4 ^ n - 3 * n - 1 := by
  sorry

end OMA.S_mse_2237441
