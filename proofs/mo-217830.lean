import OMAStatements.S_mo_217830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have h1 := Matrix.det_transpose A
  rw [h, Matrix.det_neg, Fintype.card_fin] at h1
  have h2 : ((-1 : ℝ)) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]; simp
  rw [h2] at h1
  linarith
