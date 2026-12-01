import OMAStatements.S_arxiv_2111_14689
import Mathlib

open scoped BigOperators MonoidAlgebra

namespace OMA.PGrpAlg

theorem of_mul_sum (G : Type*) [Group G] [Fintype G] (σ : G) :
    MonoidAlgebra.of ℚ G σ * ∑ g : G, MonoidAlgebra.of ℚ G g =
      ∑ g : G, MonoidAlgebra.of ℚ G g := by
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _
    (fun x => (map_mul (MonoidAlgebra.of ℚ G) σ x).symm)

end OMA.PGrpAlg

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689.main := by
  intro G _ _ σ n e
  have hN := OMA.PGrpAlg.of_mul_sum G σ
  have he : MonoidAlgebra.of ℚ G σ * e = e := by
    show MonoidAlgebra.of ℚ G σ *
      ((Fintype.card G : ℚ)⁻¹ • ∑ g : G, MonoidAlgebra.of ℚ G g) = _
    rw [mul_smul_comm, hN]
  have h1 : (1 - MonoidAlgebra.of ℚ G σ) * (1 - e) = 1 - MonoidAlgebra.of ℚ G σ := by
    rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, h1]
