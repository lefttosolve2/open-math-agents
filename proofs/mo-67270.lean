import OMAStatements.S_mo_67270
import Mathlib.Tactic

namespace D8SingularBlocks

def A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
  fun i j => if j.2=i.2 ∧ j.1.val=(i.1.val+i.2.val+1)%4 then 1 else 0

lemma diagonal_zero : ∀ i : Fin 4, ∀ r s : Fin 2, A (i,r) (i,s)=0 := by
  decide +kernel

lemma block_singular : ∀ i j : Fin 4, Matrix.det (fun r s : Fin 2 => A (i,r) (j,s))=0 := by
  decide +kernel

lemma right_inverse : A * A.transpose=1 := by
  decide +kernel

end D8SingularBlocks

theorem OMA.solution : type_of% @OMA.S_mo_67270.main :=
  ⟨D8SingularBlocks.A,D8SingularBlocks.A.transpose,D8SingularBlocks.diagonal_zero,
    D8SingularBlocks.block_singular,D8SingularBlocks.right_inverse⟩
