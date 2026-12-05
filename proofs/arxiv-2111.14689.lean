import OMAStatements.S_arxiv_2111_14689
import Mathlib

open scoped BigOperators MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689.main := by
  intro G _ _ σ n e
  have hσ : MonoidAlgebra.of ℚ G σ * e = e := by
    change MonoidAlgebra.of ℚ G σ *
          ((Fintype.card G : ℚ)⁻¹ • ∑ g : G, MonoidAlgebra.of ℚ G g) = _
    rw [mul_smul_comm, Finset.mul_sum]
    simp only [← map_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun g => MonoidAlgebra.of ℚ G g)
  have habs : (1 - MonoidAlgebra.of ℚ G σ) * (1 - e) =
      1 - MonoidAlgebra.of ℚ G σ := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hσ, sub_self, sub_zero]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, habs]
