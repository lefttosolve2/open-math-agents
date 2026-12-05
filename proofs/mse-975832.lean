import OMAStatements.S_mse_975832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_975832.main := by
  intro p q h
  by_contra hp
  exact h (fun hp' => absurd hp' hp)
