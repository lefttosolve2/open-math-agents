import Mathlib

/-!
# x^3 + y^3 = n has no solution when n ≡ 3 mod 7

The question asks to show that if `n ≡ 3 (mod 7)` then `x^3 + y^3 = n` has no solution in integers `x, y`.

Source: https://math.stackexchange.com/questions/2449538
-/

namespace OMA.S_mse_2449538

theorem main : ∀ n : ℤ, n ≡ 3 [ZMOD 7] → ¬ ∃ x y : ℤ, x ^ 3 + y ^ 3 = n := by
  sorry

end OMA.S_mse_2449538
