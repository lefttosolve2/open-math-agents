import Mathlib

/-!
# (1 + x)(1 + x²)(1 + x⁴)⋯(1 + x^{2ⁿ}) = (1 − x^{2ⁿ⁺¹})/(1 − x)

The question: give a more common proof, in particular of the inductive step, of `(1 + x)(1 + x²)(1 + x⁴)⋯(1 + x^{2ⁿ}) = (1 − x^{2ⁿ⁺¹})/(1 − x)` for `x ≠ 1`. Stated for real `x ≠ 1`. Multiplying by `1 − x`, the step is `(1 − x^{2ⁿ⁺¹})(1 + x^{2ⁿ⁺¹}) = 1 − x^{2ⁿ⁺²}`.

Source: https://math.stackexchange.com/questions/2067075
-/

namespace OMA.S_mse_2067075

theorem main : ∀ (x : ℝ) (n : ℕ), x ≠ 1 → ∏ k ∈ Finset.range (n + 1), (1 + x ^ 2 ^ k) = (1 - x ^ 2 ^ (n + 1)) / (1 - x) := by
  sorry

end OMA.S_mse_2067075
