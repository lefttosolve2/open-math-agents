import OMAStatements.S_mse_1594638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1594638.main := by
  intro a b c ha hb hc habc
  have hpos : 0 < a + b + c := by linarith
  have h3 : 27 ≤ (a + b + c) ^ 3 := by
    nlinarith [mul_nonneg hpos.le (sq_nonneg (a - b)), mul_nonneg hpos.le (sq_nonneg (b - c)), mul_nonneg hpos.le (sq_nonneg (c - a)), mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)), mul_nonneg hc.le (sq_nonneg (a - b))]
  have hs : 3 ≤ a + b + c := by nlinarith [sq_nonneg (a + b + c)]
  have key : 3 * ((1 + a) * (1 + b) * (1 + c)) ≤ 4 * (a * (1 + a) + b * (1 + b) + c * (1 + c)) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), mul_nonneg (sub_nonneg.2 hs) (by linarith : (0:ℝ) ≤ a + b + c + 6)]
  have h1a : 1 + a ≠ 0 := (by linarith : (0:ℝ) < 1 + a).ne'
  have h1b : 1 + b ≠ 0 := (by linarith : (0:ℝ) < 1 + b).ne'
  have h1c : 1 + c ≠ 0 := (by linarith : (0:ℝ) < 1 + c).ne'
  have e : a / ((1 + b) * (1 + c)) + b / ((1 + a) * (1 + c)) + c / ((1 + a) * (1 + b)) = (a * (1 + a) + b * (1 + b) + c * (1 + c)) / ((1 + a) * (1 + b) * (1 + c)) := by
    first | (field_simp; ring) | field_simp
  have hd : 0 < (1 + a) * (1 + b) * (1 + c) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [e, le_div_iff₀ hd]
  linarith
