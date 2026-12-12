import Mathlib

/-!
# 3ⁿ⁻² ≥ n⁵ for n ≥ 20

The question: prove by induction that `3ⁿ⁻² ≥ n⁵` for `n ≥ 20`. The base case is `3¹⁸ ≥ 20⁵`, and for `k ≥ 20`, `(k + 1)⁵ ≤ 3k⁵ ≤ 3·3ᵏ⁻²`.

Source: https://math.stackexchange.com/questions/4119841
-/

namespace OMA.S_mse_4119841

theorem main : ∀ n : ℕ, 20 ≤ n → n ^ 5 ≤ 3 ^ (n - 2) := by
  sorry

end OMA.S_mse_4119841
