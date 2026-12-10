import OMAStatements.S_arxiv_2309_13370
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13370.main := by
  intro M hM
  rw [Matrix.inv_def, Ring.inverse_eq_inv', transpose_smul, Matrix.smul_mulVec, smul_smul,
    mul_inv_cancel₀ hM, one_smul]
  ext i
  fin_cases i <;>
  simp [mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three, cross_apply, Pi.single_apply] <;>
  ring
