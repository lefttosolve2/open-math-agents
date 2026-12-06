import OMAStatements.S_mse_1562861
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1562861.main := by
  intro n A c v hs ho hv h
  rw [hs] at ho
  have h1 : Matrix.mulVec A (Matrix.mulVec A v) = v := by
    rw [Matrix.mulVec_mulVec, ho, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul, h, smul_smul] at h1
  have h2 : (c * c - 1) • v = 0 := by
    rw [sub_smul, h1, one_smul, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have h4 : (c - 1) * (c + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · left
      linarith
    · right
      linarith
  · exact absurd h3 hv
