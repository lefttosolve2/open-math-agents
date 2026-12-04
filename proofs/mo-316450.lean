import OMAStatements.S_mo_316450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  constructor
  · decide
  · intro c h
    rw [Real.exp_neg, ← div_eq_mul_inv] at h
    apply (Real.le_log_iff_exp_le (by norm_num)).2
    simpa using (le_div_iff₀ (Real.exp_pos c)).1 h
