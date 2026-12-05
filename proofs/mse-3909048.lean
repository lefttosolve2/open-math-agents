import OMAStatements.S_mse_3909048
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3909048.main := by
  intro n z hn hz
  have hp : 0 < n ^ (z - 1) := Real.rpow_pos_of_pos hn _
  rcases le_total z 1 with h | h
  · have : n ^ z ≤ (n + 1) ^ z := Real.rpow_le_rpow hn.le (by linarith) hz.le
    nlinarith
  · have e1 : (n + 1) ^ z = n ^ z * (1 + 1 / n) ^ z := by
      rw [← Real.mul_rpow hn.le (by positivity)]
      congr 1
      rw [mul_add, mul_one, mul_one_div_cancel hn.ne']
    have e2 : n ^ (z - 1) = n ^ z / n := Real.rpow_sub_one hn.ne' z
    have hs : (-1 : ℝ) ≤ 1 / n := by
      have : 0 < 1 / n := by positivity
      linarith
    have b := one_add_mul_self_le_rpow_one_add hs h
    have hnz : 0 < n ^ z := Real.rpow_pos_of_pos hn z
    have m := mul_le_mul_of_nonneg_left b hnz.le
    have e3 : n ^ z * (1 + z * (1 / n)) = n ^ z + z * (n ^ z / n) := by ring
    have : 0 < n ^ z / n := by positivity
    rw [e1, e2]
    nlinarith
