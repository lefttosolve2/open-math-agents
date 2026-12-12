import OMAStatements.S_mse_3385141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3385141.main := by
  intro K _ A B h
  have h1 := Matrix.rank_of_isUnit (A * B) h
  have h2 := Matrix.rank_mul_le_left A B
  have h3 := Matrix.rank_le_width A
  simp only [Fintype.card_fin] at h1
  omega
