import OMAStatements.S_mo_472989

-- Problem: mo-472989
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB
  intro A
  refine ⟨hB.eigenvalues, fun i => Sum.elim (0 : Unit → ℝ) (hB.eigenvectorBasis i : Fin n → ℝ), fun i => ?_, fun i j => ?_⟩
  · show Matrix.mulVec (Matrix.fromBlocks a 0 c B) (Sum.elim (0 : Unit → ℝ) (hB.eigenvectorBasis i : Fin n → ℝ)) = hB.eigenvalues i • Sum.elim (0 : Unit → ℝ) (hB.eigenvectorBasis i : Fin n → ℝ)
    rw [Matrix.fromBlocks_mulVec]
    funext k
    rcases k with k | k
    · simp
    · have hu := congrFun (hB.mulVec_eigenvectorBasis i) k
      simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, zero_add, Pi.smul_apply]
      exact hu
  · show dotProduct (Sum.elim (0 : Unit → ℝ) (hB.eigenvectorBasis i : Fin n → ℝ)) (Sum.elim (0 : Unit → ℝ) (hB.eigenvectorBasis j : Fin n → ℝ)) = if i = j then 1 else 0
    rw [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add]
    have h := orthonormal_iff_ite.mp hB.eigenvectorBasis.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [h]
    exact if_congr eq_comm rfl rfl
