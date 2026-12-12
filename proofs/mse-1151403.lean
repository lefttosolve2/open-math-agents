import OMAStatements.S_mse_1151403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1151403.main := by
  intro h
  have := h {0} {0} {0} ∅ (by simp) (by simp)
  exact Set.singleton_ne_empty 0 this
