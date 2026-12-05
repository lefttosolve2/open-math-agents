import OMAStatements.S_arxiv_1907_01594
import Mathlib

open OMA.S_arxiv_1907_01594 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01594.main := by
  intro t row ht hrow
  constructor
  · funext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;>
      simp [basisOperator, e0, e1, e2, e3, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, ht] <;> ring_nf <;> simp
  · funext ⟨i, k⟩
    fin_cases i <;> fin_cases k <;>
      simp [basisOperator, e0, e1, e2, e3, Matrix.vecMul, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, Matrix.kroneckerMap_apply, hrow] <;> ring_nf <;> simp
