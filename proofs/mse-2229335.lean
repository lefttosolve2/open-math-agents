import OMAStatements.S_mse_2229335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2229335.main := by
  intro x h
  by_contra hx
  push_neg at hx
  exact lt_irrefl _ (h x hx)
