import Mathlib

/-!
# cos¹⁰x ≤ 1 − x² on [0, 1/2]

The question: prove `cos¹⁰x ≤ 1 − x²` for `x ∈ [0, 0.5]`, more simply than with Taylor polynomials. With `u = sin²x ≤ 1/4`: `cos¹⁰x ≤ cos⁴x = (1 − u)² ≤ 1 − (7/4)u`; and `sin x > x − x³/6 ≥ (23/24)x`, so `(7/4)u ≥ (7/4)(23/24)²x² ≥ x²`.

Source: https://math.stackexchange.com/questions/2741126
-/

namespace OMA.S_mse_2741126

theorem main : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.cos x ^ 10 ≤ 1 - x ^ 2 := by
  sorry

end OMA.S_mse_2741126
