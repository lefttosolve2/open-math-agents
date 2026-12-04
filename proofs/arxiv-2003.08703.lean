import OMAStatements.S_arxiv_2003_08703

open OMA.S_arxiv_2003_08703 Matrix

namespace OMA.X_arxiv_2003_08703

def basisMatrix {R : Type*} [CommRing R] (τ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1,0,-2,τ;0,0,0,-1+2*τ;0,1,τ,-2;0,0,1-2*τ,0]

end OMA.X_arxiv_2003_08703

open OMA.X_arxiv_2003_08703

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_08703.main := by
  intro R _ τ h hu
  have hg : (OMA.S_arxiv_2003_08703.gram τ).det = 1 := by
    simp [OMA.S_arxiv_2003_08703.gram,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove]
    linear_combination (4*τ^2-4*τ-8)*h
  have hb : (basisMatrix τ).det = -(5 : R) := by
    simp [basisMatrix,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.submatrix_apply,Fin.succAbove]
    linear_combination -4*h
  refine ⟨hg,basisMatrix τ,hb.symm ▸ hu.neg,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisMatrix,OMA.S_arxiv_2003_08703.gram,blocks,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    first
     | (ring <;> done)
     | (linear_combination 3*h <;> done)
     | (linear_combination -2*h <;> done)
     | linear_combination (τ-1)*h
