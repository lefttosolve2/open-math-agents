import OMAStatements.S_mse_741026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_741026.main := by
  intro n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := by positivity
  have hx1 : (n : ℝ) / ((n : ℝ) + 1) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by positivity)]
    intro h
    linarith
  have h := Real.log_lt_sub_one_of_pos hx hx1
  have e1 : Real.log (1 + 1 / (n : ℝ)) = -Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
    rw [← Real.log_inv, inv_div]
    congr 1
    first | (field_simp; ring) | field_simp
  have e2 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
    rw [div_sub_one (by positivity)]
    ring
  linarith
