import OMAStatements.S_mse_2616990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2616990.main := by
  intro R _ e he
  by_cases h0 : e = 0
  · exact Or.inl h0
  by_cases h1 : e = 1
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ⟨h0, 1 - e, sub_ne_zero.mpr (Ne.symm h1), ?_⟩)
  rw [mul_sub, mul_one, he, sub_self]
