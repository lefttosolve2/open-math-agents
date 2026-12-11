import OMAStatements.S_mse_3142503
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3142503.main := by
  intro A
  by_contra h
  have hu : IsUnit (A * A.transpose) := (Matrix.isUnit_iff_isUnit_det (A * A.transpose)).mpr (Ne.isUnit h)
  have h1 := Matrix.rank_of_isUnit _ hu
  have h2 := Matrix.rank_mul_le_left A A.transpose
  have h3 := Matrix.rank_le_width A
  rw [Fintype.card_fin] at h1
  omega
