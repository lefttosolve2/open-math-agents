import OMAStatements.S_mo_344894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  classical
  intro R M _ _ _ n P hd h T
  choose U hU using fun i => h P.det hd (T i)
  refine ⟨OMA.S_mo_344894.matVecMul P.adjugate U, ?_⟩
  funext i
  rw [hU i]
  simp only [OMA.S_mo_344894.matVecMul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_adjugate]
  simp [Matrix.smul_apply, Matrix.one_apply, ite_smul]