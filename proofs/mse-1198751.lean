import OMAStatements.S_mse_1198751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1198751.main := by
  intro K _ A hA c v hv hAv
  have h1 : A.mulVec (A.mulVec v) = v := by rw [Matrix.mulVec_mulVec, ← sq, hA, Matrix.one_mulVec]
  rw [hAv, Matrix.mulVec_smul, hAv, smul_smul] at h1
  have h2 : (c * c - 1) • v = 0 := by rw [sub_smul, h1, one_smul, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · exact mul_self_eq_one_iff.1 (sub_eq_zero.1 h)
  · exact absurd h hv
