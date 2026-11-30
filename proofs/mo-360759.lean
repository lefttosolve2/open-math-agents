import OMAStatements.S_mo_360759

open Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_360759.main := by
  intro V _ _ G _
  let h := G.isHermitian_lapMatrix ℝ
  let b := h.eigenvectorBasis
  let freq := h.eigenvalues
  refine ⟨b, freq, h.mulVec_eigenvectorBasis, fun x => ⟨b.sum_repr x, ?_, ?_⟩⟩
  · rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
  · have hx : (∑ j, b.repr x j • ⇑(b j)) = ⇑x := by
      convert (congrArg (WithLp.linearEquiv 2 ℝ (V → ℝ)) (b.sum_repr x)) using 1
      simp only [map_sum, map_smul]
      all_goals rfl
    conv_lhs => rw [← hx]
    rw [Matrix.mulVec_sum]
    congr 1
    funext j
    rw [Matrix.mulVec_smul, h.mulVec_eigenvectorBasis, smul_smul, mul_comm]
