import OMAStatements.S_mse_1037738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1037738.main := by
  intro n A l v hA hv h
  have h1 : (A * A).mulVec v = (l * l) • v := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul]
  rw [hA, Matrix.one_mulVec] at h1
  have h2 : (l * l - 1) • v = 0 := by
    rw [sub_smul, ← h1, one_smul, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · have h4 : (l - 1) * (l + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · left
      linarith
    · right
      linarith
  · exact absurd h3 hv
