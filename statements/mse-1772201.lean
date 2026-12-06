import Mathlib

/-!
# 2^{n+1} ≤ 3ⁿ for n ≥ 2

The question: prove that if `n ∈ ℕ` and `n ≥ 2`, then `2^{n+1} ≤ 3^n`. Induction: `2³ = 8 ≤ 9 = 3²`, and `2^{k+2} = 2·2^{k+1} ≤ 2·3^k ≤ 3^{k+1}`.

Source: https://math.stackexchange.com/questions/1772201
-/

namespace OMA.S_mse_1772201

theorem main : ∀ n : ℕ, 2 ≤ n → 2 ^ (n + 1) ≤ 3 ^ n := by
  sorry

end OMA.S_mse_1772201
