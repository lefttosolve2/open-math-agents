import OMAStatements.S_mse_960865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_960865.main := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> decide
