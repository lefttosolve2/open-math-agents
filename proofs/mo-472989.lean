import OMAStatements.S_mo_472989

open Matrix
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_472989.main := by
  intro n a c B hB
  let e := hB.eigenvectorBasis
  refine ⟨hB.eigenvalues, fun i => Sum.elim 0 (e i), ?_, ?_⟩
  · intro i
    rw [fromBlocks_mulVec]
    ext j
    cases j with
    | inl j => simp
    | inr j => simpa [e] using congrFun (hB.mulVec_eigenvectorBasis i) j
  · intro i j
    have hij := (orthonormal_iff_ite.mp e.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hij
    simpa [dotProduct, Fintype.sum_sum_type, mul_comm] using hij
