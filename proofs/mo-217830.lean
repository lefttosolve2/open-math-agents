import OMAStatements.S_mo_217830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 : A.det = (-1) ^ (2 * k + 1) * A.det := by
    conv_lhs => rw [← Matrix.det_transpose, h, Matrix.det_neg, Fintype.card_fin]
  rw [Odd.neg_one_pow ⟨k, rfl⟩] at h1
  linarith
