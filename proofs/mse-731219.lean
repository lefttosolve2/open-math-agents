import OMAStatements.S_mse_731219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_731219.main := by
  intro n m A hnm
  by_contra hdet
  have hu : IsUnit (A.transpose * A) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have h1 : (A.transpose * A).rank = m := by
    rw [Matrix.rank_of_isUnit _ hu]
    simp
  have h2 : (A.transpose * A).rank ≤ A.rank := Matrix.rank_mul_le_right _ _
  have h3 : A.rank ≤ n := by
    have := Matrix.rank_le_card_height A
    simpa using this
  omega
