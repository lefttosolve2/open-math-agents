import OMAStatements.S_mo_86356

open OMA.S_mo_86356

theorem OMA.solution : type_of% @OMA.S_mo_86356.main := by
  intro p W hW
  have hA : (W⁻¹).PosDef := hW.inv
  set A := W⁻¹ with hAdef
  set b := hA.isHermitian.eigenvectorBasis with hb
  set e := hA.isHermitian.eigenvalues with he
  have key : ∀ j, Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) A (b j) = e j • b j := by
    intro j
    apply WithLp.ofLp_injective
    rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul]
    exact hA.isHermitian.mulVec_eigenvectorBasis j
  have htr : A.trace = ∑ j, e j := by
    simpa using hA.isHermitian.trace_eq_sum_eigenvalues
  have hpos : ∀ j, 0 ≤ e j := fun j => (hA.eigenvalues_pos j).le
  rw [htr]
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ => hpos j) fun x => ?_
  conv_lhs => rw [← b.sum_repr' x]
  rw [map_sum]
  simp_rw [map_smul, key]
  calc ‖∑ j, inner ℝ (b j) x • e j • b j‖ ≤ ∑ j, ‖inner ℝ (b j) x • e j • b j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j, e j * ‖x‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, norm_smul, b.orthonormal.1 j, mul_one, Real.norm_of_nonneg (hpos j)]
        have h1 : ‖inner ℝ (b j) x‖ ≤ ‖x‖ := by
          have := norm_inner_le_norm (𝕜 := ℝ) (b j) x
          rwa [b.orthonormal.1 j, one_mul] at this
        nlinarith [hpos j, norm_nonneg (inner ℝ (b j) x)]
    _ = (∑ j, e j) * ‖x‖ := by rw [Finset.sum_mul]
