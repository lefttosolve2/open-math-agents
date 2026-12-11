import Mathlib

/-!
# 16…6³ + 50…0³ + 33…3³ = 16…650…033…3

The question asks how to prove the pattern `1³ + 5³ + 3³ = 153`, `16³ + 50³ + 33³ = 165033`, `166³ + 500³ + 333³ = 166500333`, and so on.
Formalized here for every `n`: with `a = 16…6`, `b = 50…0`, `c = 33…3` the `n`-digit numbers given by `6a + 4 = 10ⁿ`, `2b = 10ⁿ`, `3c + 1 = 10ⁿ`, the sum `a³ + b³ + c³` equals the concatenation `a·10²ⁿ + b·10ⁿ + c`.

Source: https://math.stackexchange.com/questions/1646685
-/

namespace OMA.S_mse_1646685

theorem main : ∀ n a b c : ℕ, 6 * a + 4 = 10 ^ n → 2 * b = 10 ^ n → 3 * c + 1 = 10 ^ n → a ^ 3 + b ^ 3 + c ^ 3 = a * 10 ^ (2 * n) + b * 10 ^ n + c := by
  sorry

end OMA.S_mse_1646685
