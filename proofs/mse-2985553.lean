import OMAStatements.S_mse_2985553
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2985553.main := by
  intro a b c hb hc h
  subst h
  exact ⟨b ^ 2 + b * c + c ^ 2, by positivity, by ring⟩
