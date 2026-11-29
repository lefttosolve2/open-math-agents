import OMAStatements.S_mo_202874

-- Credit: @Oceanswave
/-! Direct proof of `mo-202874`: two-sided diagonal unitary multiplication preserves unitarity and entrywise norms. -/

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  refine ⟨mul_mem (mul_mem ha hU) hb, fun i j => ?_⟩
  have hnorm : ∀ d : Fin N → ℂ, Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin N) ℂ →
      ∀ k, ‖d k‖ = 1 := fun d hd k => by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at hd
    have hn := congrArg norm (show d k * star (d k) = 1 by
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.mul_apply, Pi.star_apply] using congrFun (congrFun hd k) k)
    rw [norm_mul, Complex.star_def, Complex.norm_conj, norm_one] at hn
    exact le_antisymm (by nlinarith [norm_nonneg (d k)]) (by nlinarith [norm_nonneg (d k)])
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, hnorm a ha i, hnorm b hb j, one_mul, mul_one]
