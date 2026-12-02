import OMAStatements.S_mse_4015885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4015885.main := by
  intro S
  by_cases h : S.Finite
  · exact Or.inl h
  · exact Or.inr ⟨h, S.to_countable⟩
