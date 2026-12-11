import OMAStatements.S_mse_2032482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2032482.main := by
  intro n A hA c v hv hev
  have h1 : Matrix.mulVec A (Matrix.mulVec A v) = 0 := by
    rw [Matrix.mulVec_mulVec, hA, Matrix.zero_mulVec]
  rw [hev, Matrix.mulVec_smul, hev, smul_smul] at h1
  rcases smul_eq_zero.mp h1 with h | h
  · exact mul_self_eq_zero.mp h
  · exact absurd h hv
