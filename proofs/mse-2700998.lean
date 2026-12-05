import OMAStatements.S_mse_2700998
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2700998.main := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro x h1 h2
    interval_cases x <;> first | norm_num | decide
  · rintro n ⟨hn, h⟩
    by_contra hlt
    push_neg at hlt
    have h2 := h 2 le_rfl (by norm_num)
    interval_cases n <;> first | norm_num at h2 | simp at h2
