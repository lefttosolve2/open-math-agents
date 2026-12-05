import OMAStatements.S_mse_544218
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_544218.main := by
  intro a b c ha hb hc
  have key : ∀ x y z : ℝ, 0 < z → 0 ≤ (x - 1) * (y - 1) → 2 * (x * y + y * z + z * x) ≤ x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * z + 1 := by
    intro x y z hz hxy
    nlinarith [mul_nonneg hz.le hxy, sq_nonneg (x - y), sq_nonneg (z - 1)]
  rcases le_total a 1 with ha1 | ha1 <;> rcases le_total b 1 with hb1 | hb1 <;> rcases le_total c 1 with hc1 | hc1
  all_goals first
    | (have := key a b c hc (by nlinarith); linarith)
    | (have := key b c a ha (by nlinarith); linarith)
    | (have := key c a b hb (by nlinarith); linarith)
