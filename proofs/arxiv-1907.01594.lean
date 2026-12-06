import OMAStatements.S_arxiv_1907_01594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01594.main := by
  intro t row h1 h2
  constructor <;> funext ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [OMA.S_arxiv_1907_01594.basisOperator, OMA.S_arxiv_1907_01594.e0,
      OMA.S_arxiv_1907_01594.e1, OMA.S_arxiv_1907_01594.e2, OMA.S_arxiv_1907_01594.e3,
      Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, h1, h2] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring
