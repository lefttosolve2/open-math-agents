import Mathlib

/-!
# n! + 10 is a perfect square only for n = 3

The question: when is `n! + 10` a perfect square? Only for `n = 3` (`3! + 10 = 16`). For `n ≥ 4`, `4` divides `n!`, so `n! + 10 ≡ 2 (mod 4)`, which no square is; `n = 0, 1, 2` give `11, 11, 12`.

Source: https://math.stackexchange.com/questions/1163184
-/

namespace OMA.S_mse_1163184

theorem main : ∀ n : ℕ, (∃ m : ℕ, Nat.factorial n + 10 = m ^ 2) ↔ n = 3 := by
  sorry

end OMA.S_mse_1163184
