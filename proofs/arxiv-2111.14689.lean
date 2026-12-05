import OMAStatements.S_arxiv_2111_14689
import Mathlib

/-!
Left multiplication by σ permutes the group elements, so σ fixes the sum of all group
elements; hence (1 - σ) * e = 0, so (1 - σ) * (1 - e) = 1 - σ, and induction on n finishes.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689.main := by
  intro G _ _ σ n e
  have hsum : MonoidAlgebra.of ℚ G σ * ∑ g : G, MonoidAlgebra.of ℚ G g =
      ∑ g : G, MonoidAlgebra.of ℚ G g := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun g => (map_mul _ σ g).symm)
  have h0 : (1 - MonoidAlgebra.of ℚ G σ) * e = 0 := by
    show (1 - MonoidAlgebra.of ℚ G σ) *
      ((Fintype.card G : ℚ)⁻¹ • ∑ g : G, MonoidAlgebra.of ℚ G g) = 0
    rw [mul_smul_comm, sub_mul, one_mul, hsum, sub_self, smul_zero]
  have h1 : (1 - MonoidAlgebra.of ℚ G σ) * (1 - e) = 1 - MonoidAlgebra.of ℚ G σ := by
    rw [mul_sub, mul_one, h0, sub_zero]
  induction n with
  | zero => rw [pow_zero, mul_one]
  | succ m ih => rw [pow_succ, ← mul_assoc, ih, h1]
