import OMAStatements.S_mo_366373
import Mathlib

open OMA.S_mo_366373

theorem OMA.solution : type_of% @OMA.S_mo_366373.main := by
  intro m A B K hAB hK
  constructor
  · intro h
    have h2 : A + B = K⁻¹ := by
      rw [← h, Matrix.nonsing_inv_nonsing_inv _ hAB]
    exact eq_sub_of_add_eq' h2
  · intro h
    have h2 : A + B = K⁻¹ := by
      rw [h]; abel
    rw [h2, Matrix.nonsing_inv_nonsing_inv _ hK]
