import OMAStatements.S_mse_4185568
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4185568.main := by
  constructor
  · exact ⟨by norm_num, by norm_num⟩
  · rintro n ⟨hn0, hn⟩
    by_contra hlt
    push_neg at hlt
    interval_cases n <;> norm_num at hn
