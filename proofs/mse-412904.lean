import OMAStatements.S_mse_412904
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_412904.main := by
  intro m n A B hmn
  by_contra h
  have h1 : (B * A).rank = n := by
    have h3 := Matrix.rank_of_isUnit (B * A) ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h))
    simpa using h3
  have h2 : (B * A).rank ≤ m := by
    have h4 := (Matrix.rank_mul_le_right B A).trans (Matrix.rank_le_card_height A)
    simpa using h4
  omega
