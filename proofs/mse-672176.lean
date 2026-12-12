import OMAStatements.S_mse_672176
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_672176.main := by
  intro n A hA
  constructor
  · rw [← Matrix.exp_transpose, hA, ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A)), neg_add_cancel, NormedSpace.exp_zero]
  · rw [← Matrix.exp_transpose, hA, ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A)), add_neg_cancel, NormedSpace.exp_zero]
