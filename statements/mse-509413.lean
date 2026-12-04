import Mathlib

/-!
# 6 divides (3n)!/(n!)^3

The question asks how to prove that `6` divides the multinomial coefficient `(3n)!/(n!)^3`.
Formalized here for natural `n ≥ 1` (for `n = 0` the quotient is `1`), with natural-number division.

Source: https://math.stackexchange.com/questions/509413
-/

namespace OMA.S_mse_509413

theorem main : ∀ n : ℕ, 1 ≤ n → 6 ∣ Nat.factorial (3 * n) / (Nat.factorial n) ^ 3 := by
  sorry

end OMA.S_mse_509413
