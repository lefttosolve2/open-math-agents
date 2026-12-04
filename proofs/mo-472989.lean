import OMAStatements.S_mo_472989

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB A
  let b := hB.eigenvectorBasis
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (fun j => (b i) j), ?_, ?_⟩
  · intro i
    ext x
    rcases x with u | j
    · simp [A, Matrix.fromBlocks_mulVec, Matrix.mulVec, dotProduct]
    · simp only [A, Matrix.fromBlocks_mulVec, Sum.elim_inr, Matrix.mulVec_zero, zero_add,
        Pi.smul_apply, smul_eq_mul]
      have heig := hB.mulVec_eigenvectorBasis i
      have hj := congrFun heig j
      simpa [b, Pi.smul_apply, smul_eq_mul] using hj
  · intro i j
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    have horth := (orthonormal_iff_ite.mp b.orthonormal) i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth
