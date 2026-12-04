import OMAStatements.S_arxiv_2111_14689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689.main := by
  intro G _ _ σ n e
  have hsum : MonoidAlgebra.of ℚ G σ * ∑ g : G, MonoidAlgebra.of ℚ G g
      = ∑ g : G, MonoidAlgebra.of ℚ G g := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun g => MonoidAlgebra.of ℚ G g)
  have he : MonoidAlgebra.of ℚ G σ * e = e := by
    show MonoidAlgebra.of ℚ G σ * ((Fintype.card G : ℚ)⁻¹ • ∑ g : G, MonoidAlgebra.of ℚ G g) = _
    rw [mul_smul_comm, hsum]
  have key : (1 - MonoidAlgebra.of ℚ G σ) * (1 - e) = 1 - MonoidAlgebra.of ℚ G σ := by
    rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]
  induction n with
  | zero => rw [pow_zero, mul_one]
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, key]
