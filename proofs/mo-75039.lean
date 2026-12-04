import OMAStatements.S_mo_75039
import Mathlib

-- Finite check over 1 <= i, k <= 6; the maximum 9 is attained at i = 4, k = 5.

theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  constructor
  · intro i k hi1 hi7 hk1 hk7 h
    interval_cases i <;> interval_cases k <;> simp_all
  · exact ⟨4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
