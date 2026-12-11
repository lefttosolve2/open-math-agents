import Mathlib

/-!
# An integer congruent to 4 mod 9 is not a sum of three cubes

The question asks to show that if `n ≡ 4 (mod 9)`, then `n` cannot be written as the sum of three cubes of integers.

Source: https://math.stackexchange.com/questions/1566171
-/

namespace OMA.S_mse_1566171

theorem main : ∀ n x y z : ℤ, n % 9 = 4 → n ≠ x ^ 3 + y ^ 3 + z ^ 3 := by
  sorry

end OMA.S_mse_1566171
