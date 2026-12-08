import Mathlib

/-!
# 7 divides 4·9ⁿ + 3·2ⁿ for all n > 0

The question: prove that `4·9ⁿ + 3·2ⁿ` is divisible by `7` for all `n > 0`. By induction: `4·9ⁿ⁺¹ + 3·2ⁿ⁺¹ = 2(4·9ⁿ + 3·2ⁿ) + 7·4·9ⁿ`.

Source: https://math.stackexchange.com/questions/17041
-/

namespace OMA.S_mse_17041

theorem main : ∀ n : ℕ, 0 < n → 7 ∣ 4 * 9 ^ n + 3 * 2 ^ n := by
  sorry

end OMA.S_mse_17041
