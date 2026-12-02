import OMAStatements.S_mo_472989
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB
  intro A
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (⇑(hB.eigenvectorBasis i)), fun i => ?_,
    fun i j => ?_⟩
  · show fromBlocks a (0 : Matrix Unit (Fin n) ℝ) c B
        *ᵥ Sum.elim (0 : Unit → ℝ) (⇑(hB.eigenvectorBasis i)) = _
    rw [Matrix.fromBlocks_mulVec]
    have h1 : (Sum.elim (0 : Unit → ℝ) (⇑(hB.eigenvectorBasis i))) ∘ Sum.inl = 0 := rfl
    have h2 : (Sum.elim (0 : Unit → ℝ) (⇑(hB.eigenvectorBasis i))) ∘ Sum.inr
        = ⇑(hB.eigenvectorBasis i) := rfl
    rw [h1, h2, hB.mulVec_eigenvectorBasis i, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.zero_mulVec, add_zero, zero_add]
    funext x
    cases x <;> simp
  · show Sum.elim (0 : Unit → ℝ) (⇑(hB.eigenvectorBasis i))
        ⬝ᵥ Sum.elim (0 : Unit → ℝ) (⇑(hB.eigenvectorBasis j)) = _
    rw [sumElim_dotProduct_sumElim]
    have h3 := orthonormal_iff_ite.1 hB.eigenvectorBasis.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h3
    simp only [star_trivial] at h3
    have h4 : (⇑(hB.eigenvectorBasis i)) ⬝ᵥ (⇑(hB.eigenvectorBasis j))
        = if j = i then (1 : ℝ) else 0 := h3
    rw [h4, zero_dotProduct, zero_add]
    by_cases hij : i = j
    · subst hij
      simp
    · have hji : j ≠ i := fun h => hij h.symm
      rw [if_neg hji, if_neg hij]
