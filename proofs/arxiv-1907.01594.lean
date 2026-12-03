import OMAStatements.S_arxiv_1907_01594
import Mathlib

/-!
The operator is twice the projection onto antisymmetric tensors: its only nonzero entries
are 2 at ((0,1),(0,1)), ((1,0),(1,0)) and -2 at ((0,1),(1,0)), ((1,0),(0,1)).
We expand every component of the products and use the symmetry hypothesis.
-/

open OMA.S_arxiv_1907_01594 in
open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01594.main := by
  intro t row ht hr
  constructor
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, basisOperator,
        e0, e1, e2, e3, Matrix.kroneckerMap_apply, ht] <;> ring
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, basisOperator,
        e0, e1, e2, e3, Matrix.kroneckerMap_apply, hr] <;> ring
