import OMAStatements.S_mse_2754333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2754333.main := by
  intro a b x h
  exact ⟨-(x + a), by linear_combination h⟩
