import OMAStatements.S_mse_2161515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2161515.main := by
  intro a b c h
  have hc : c = -a - b := by linarith
  subst hc
  exact ⟨4 * (a ^ 2 + b ^ 2 + (-a - b) ^ 2), by ring⟩
