import OMAStatements.S_arxiv_2309_13370
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13370.main := by
  intro M hM
  rw [Matrix.inv_def, transpose_smul, smul_mulVec, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hM, one_smul]
  ext i
  fin_cases i <;> simp [adjugate_fin_three, cross_apply, mulVec, dotProduct, Pi.single_apply] <;> ring
