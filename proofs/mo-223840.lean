import OMAStatements.S_mo_223840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_223840.main := by
  intro n N ha M i j
  ext r c
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  change (∑ x, N i x r * N j c x) = ∑ x, N i j x * N x c r
  rw [ha i j c r]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
