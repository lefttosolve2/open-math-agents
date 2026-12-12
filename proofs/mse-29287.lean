import OMAStatements.S_mse_29287
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_29287.main := by
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hne : ((n : ℝ) + 1) / n ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hn'.ne']
    intro h
    linarith
  have hA := Real.log_lt_sub_one_of_pos (div_pos h1 hn') hne
  rw [Real.log_div h1.ne' hn'.ne'] at hA
  have hne2 : (n : ℝ) / ((n : ℝ) + 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq h1.ne']
    intro h
    linarith
  have hB := Real.log_lt_sub_one_of_pos (div_pos hn' h1) hne2
  rw [Real.log_div hn'.ne' h1.ne'] at hB
  have e1 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
    first | (field_simp; ring) | field_simp
  have e2 : ((n : ℝ) + 1) / n - 1 = 1 / (n : ℝ) := by
    first | (field_simp; ring) | field_simp
  constructor
  · linarith
  · linarith
