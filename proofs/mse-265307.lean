import OMAStatements.S_mse_265307
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_265307.main := by
  intro S T _ h
  have h1 := Matrix.rank_mul_le_left S T
  have h2 := Matrix.rank_le_width S
  rw [h, Matrix.rank_one, Fintype.card_fin] at h1
  omega
