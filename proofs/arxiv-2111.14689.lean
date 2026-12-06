import OMAStatements.S_arxiv_2111_14689
import Mathlib

/-!
# Proof of arXiv:2111.14689: Augmentation-factor absorption identity

For a finite group `G`, element `σ : G`, and `e = (|G| : ℚ)⁻¹ • ∑ g : G, of ℚ G g` in `ℚ[G]`,
left multiplication by `of ℚ G σ` permutes the group basis, so `of ℚ G σ * e = e`.
Hence `(1 - of ℚ G σ) * (1 - e) = 1 - of ℚ G σ`, and by induction on `n`,
`(1 - of ℚ G σ) * (1 - e) ^ n = 1 - of ℚ G σ`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689.main := by
  intro G _ _ σ n e
  have hs : MonoidAlgebra.of ℚ G σ * ∑ g : G, MonoidAlgebra.of ℚ G g =
      ∑ g : G, MonoidAlgebra.of ℚ G g := by
    rw [Finset.mul_sum]
    have hmul : ∀ g : G, MonoidAlgebra.of ℚ G σ * MonoidAlgebra.of ℚ G g =
        MonoidAlgebra.of ℚ G (σ * g) := fun g => ((MonoidAlgebra.of ℚ G).map_mul σ g).symm
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  have he : MonoidAlgebra.of ℚ G σ * e = e := by
    dsimp [e]
    rw [Algebra.mul_smul_comm, hs]
  have habs : (1 - MonoidAlgebra.of ℚ G σ) * (1 - e) = 1 - MonoidAlgebra.of ℚ G σ := by
    rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, habs, ih]
