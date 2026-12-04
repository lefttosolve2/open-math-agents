import OMAStatements.S_mo_336774

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hOpen hZero hConvex hBounded
  have hNhds := hOpen.mem_nhds hZero
  have hAbsorbent : Absorbent ℝ U := absorbent_nhds_zero hNhds
  have hVonNBounded : Bornology.IsVonNBounded ℝ U :=
    NormedSpace.isVonNBounded_of_isBounded ℝ hBounded
  refine ⟨continuous_gauge hConvex hNhds, ?_, ?_, gauge_add_le hConvex hAbsorbent,
    setOfPred_gauge_lt_one_eq_self_of_isOpen hConvex hZero hOpen⟩
  · intro x
    exact ⟨gauge_nonneg x, gauge_eq_zero hAbsorbent hVonNBounded⟩
  · intro r x hr
    exact gauge_smul_of_nonneg hr x
