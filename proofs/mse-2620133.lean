import OMAStatements.S_mse_2620133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2620133.main := by
  intro m n A B hmn hu
  have h1 := Matrix.rank_of_isUnit (A * B) hu
  have h2 := Matrix.rank_mul_le_right A B
  have h3 := Matrix.rank_le_height B
  rw [h1, Fintype.card_fin] at h2
  omega
