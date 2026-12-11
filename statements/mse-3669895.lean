import Mathlib

/-!
# 103x⁵ ≡ 1 (mod 23) forces x ≡ 17 (mod 23)

The question: find an integer `0 < n < 23` such that, if `x ∈ ℤ` is a solution to `103x⁵ ≡ 1 (mod 23)`, then `x ≡ n (mod 23)`. Answer: `n = 17` (which is itself a solution).

Source: https://math.stackexchange.com/questions/3669895
-/

namespace OMA.S_mse_3669895

theorem main : 103 * 17 ^ 5 ≡ 1 [ZMOD 23] ∧ ∀ x : ℤ, 103 * x ^ 5 ≡ 1 [ZMOD 23] → x ≡ 17 [ZMOD 23] := by
  sorry

end OMA.S_mse_3669895
