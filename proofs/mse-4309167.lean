import OMAStatements.S_mse_4309167
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4309167.main := by
  intro x y z hx hy hz h
  have h1 : (x + y + z) ^ 2 ≤ 3 * (x * y * z) := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have h2 : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    nlinarith [mul_nonneg (add_nonneg (add_nonneg hx.le hy.le) hz.le) (sq_nonneg (x - y)),
      mul_nonneg (add_nonneg (add_nonneg hx.le hy.le) hz.le) (sq_nonneg (y - z)),
      mul_nonneg (add_nonneg (add_nonneg hx.le hy.le) hz.le) (sq_nonneg (x - z)),
      mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (x - z)),
      mul_nonneg hz.le (sq_nonneg (x - y))]
  have hs0 : 0 < x + y + z := by linarith
  have h3 : 9 * (x + y + z) ^ 2 ≤ (x + y + z) ^ 3 := by linarith
  have hs : 9 ≤ x + y + z := by
    by_contra hc
    push_neg at hc
    have h4 : (x + y + z) ^ 2 * (x + y + z) < (x + y + z) ^ 2 * 9 :=
      mul_lt_mul_of_pos_left hc (pow_pos hs0 2)
    nlinarith
  have hp : 27 ≤ x * y * z := by nlinarith
  have h6 : 3 * (x * y * z) * (x + y + z) ≤ (x * y + y * z + z * x) ^ 2 := by
    nlinarith [sq_nonneg (x * y - y * z), sq_nonneg (y * z - z * x), sq_nonneg (x * y - z * x)]
  have h7 : 27 * 9 ≤ (x * y * z) * (x + y + z) := mul_le_mul hp hs (by norm_num) (by positivity)
  have hq0 : 0 < x * y + y * z + z * x := by positivity
  have hq : 27 ≤ x * y + y * z + z * x := by nlinarith
  exact ⟨hp, hq, hs⟩
