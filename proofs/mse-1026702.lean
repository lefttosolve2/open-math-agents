import OMAStatements.S_mse_1026702
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1026702.main := by
  intro a b c x y z ha hb hc h1 h2 h3 hs
  have hz : z = -x - y := by linarith
  subst hz
  have p1 : 0 < (a + b) ^ 2 - c ^ 2 := by nlinarith [mul_pos (sub_pos.2 h1) (add_pos (add_pos ha hb) hc)]
  have p2 : 0 < c ^ 2 - (a - b) ^ 2 := by nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 h3)]
  have key : 4 * a * b * (a ^ 2 * y * (-x - y) + b ^ 2 * (-x - y) * x + c ^ 2 * x * y) ≤ 0 := by
    nlinarith [mul_nonneg p1.le (sq_nonneg (b * x + a * y)), mul_nonneg p2.le (sq_nonneg (b * x - a * y))]
  by_contra hcon
  push_neg at hcon
  have := mul_pos (show (0 : ℝ) < 4 * a * b by positivity) hcon
  linarith
