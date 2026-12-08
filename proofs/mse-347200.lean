import OMAStatements.S_mse_347200
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_347200.main := by
  intro k hk
  have hk0 : k ≠ 0 := ne_of_gt (by linarith)
  have hk1 : k - 1 ≠ 0 := ne_of_gt (by linarith)
  have hpos : 0 < 1 / k := one_div_pos.mpr (by linarith)
  have hx : |1 / k| < 1 := by
    rw [abs_of_pos hpos, div_lt_one (by linarith)]
    exact hk
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
  have e1 : -Real.log (1 - 1 / k) = Real.log (k / (k - 1)) := by
    rw [← Real.log_inv]
    congr 1
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e1] at h
  have e2 : (fun n : ℕ => 1 / (((n : ℝ) + 1) * k ^ (n + 1))) = fun n : ℕ => (1 / k) ^ (n + 1) / ((n : ℝ) + 1) := by
    funext n
    rw [one_div_pow, div_div, mul_comm (k ^ (n + 1))]
  rw [e2]
  exact h
