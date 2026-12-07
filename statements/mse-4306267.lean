import Mathlib

/-!
# 5²ⁿ + 2²ⁿ ≡ 2²ⁿ⁺¹ (mod 21)

The question: prove that for every nonnegative integer `n`, `5^{2n} + 2^{2n} ≡ 2^{2n+1} (mod 21)`. `25 ≡ 4 (mod 21)`, so `5^{2n} ≡ 4ⁿ`, and `2^{2n+1} = 4ⁿ + 4ⁿ`.

Source: https://math.stackexchange.com/questions/4306267
-/

namespace OMA.S_mse_4306267

theorem main : ∀ n : ℕ, 5 ^ (2 * n) + 2 ^ (2 * n) ≡ 2 ^ (2 * n + 1) [MOD 21] := by
  sorry

end OMA.S_mse_4306267
