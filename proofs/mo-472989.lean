import OMAStatements.S_mo_472989

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB
  dsimp only
  let w (i : Fin n) : Fin n → ℝ := hB.eigenvectorBasis i
  let v (i : Fin n) : Unit ⊕ Fin n → ℝ := Sum.elim 0 (w i)
  refine ⟨hB.eigenvalues,v,?_,?_⟩
  · intro i
    rw [fromBlocks_mulVec]
    change Sum.elim (a *ᵥ 0 + 0 *ᵥ w i) (c *ᵥ 0 + B *ᵥ w i) =
      hB.eigenvalues i • v i
    have hi : B *ᵥ w i = hB.eigenvalues i • w i := hB.mulVec_eigenvectorBasis i
    rw [hi]
    funext x
    cases x <;> simp [v]
  · intro i j
    have h := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [v, w, dotProduct, Fintype.sum_sum_type, eq_comm] using h
