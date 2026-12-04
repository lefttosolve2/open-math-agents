import OMAStatements.S_arxiv_2504_13783
import Mathlib
open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_13783.main := by
  refine ⟨?_, ?_⟩
  · intro x y z
    ext i
    fin_cases i <;>
      simp [OMA.S_arxiv_2504_13783.restrictedPolynomials,
        OMA.S_arxiv_2504_13783.coefficientRows, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring
  · apply Matrix.linearIndependent_rows_of_det_ne_zero
    change Matrix.det OMA.S_arxiv_2504_13783.coefficientRows ≠ 0
    rw [Matrix.det_fin_three]
    simp [OMA.S_arxiv_2504_13783.coefficientRows]
    norm_num
