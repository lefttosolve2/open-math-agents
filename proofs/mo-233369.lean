import OMAStatements.S_mo_233369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233369.main := by
  intro n A B h i j hij
  have : (A*B) i j = (A*B) j j := by simp [Matrix.mul_apply, hij]
  rw [h] at this
  by_contra hne
  simp [hne] at this
