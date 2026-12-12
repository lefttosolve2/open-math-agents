import OMAStatements.S_mse_4269988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4269988.main := by
  constructor
  · intro m t r h1 h2
    rcases le_total ((2 : ℤ) ^ r) t with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      rw [abs_sub_comm]
      exact le_trans (by omega) (le_abs_self _)
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      exact le_trans (by omega) (le_abs_self _)
  · exact ⟨5, 1, 7, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
