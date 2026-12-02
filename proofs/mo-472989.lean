import OMAStatements.S_mo_472989
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB
  intro A
  set e := hB.eigenvectorBasis
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (⇑(e i)), ?_, ?_⟩
  · intro i
    have hm := hB.mulVec_eigenvectorBasis i
    simp only [A]
    rw [Matrix.fromBlocks_mulVec]
    funext k
    rcases k with k | k
    · simp
    · simp only [Sum.elim_inr]
      have h1 : ((Sum.elim 0 (⇑(e i)) : Unit ⊕ Fin n → ℝ) ∘ Sum.inl) = 0 := by funext; simp
      have h2 : ((Sum.elim 0 (⇑(e i)) : Unit ⊕ Fin n → ℝ) ∘ Sum.inr) = ⇑(e i) := by funext; simp
      rw [h1, h2, Matrix.mulVec_zero, zero_add, hm]
      simp [e]
  · intro i j
    have ho := orthonormal_iff_ite.mp e.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at ho
    rw [← ho]
    simp [dotProduct, Fintype.sum_sum_type, mul_comm]
