import OMAStatements.S_mo_429443

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  constructor
  · rw [UniformSpace.toTopologicalSpace_comap]
    exact Real.isOpenEmbedding_exp.isInducing.eq_induced.symm
  · intro he
    have hu : UniformContinuous Real.exp :=
      uniformContinuous_iff_le_comap.mpr he.symm.le
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu 1 zero_lt_one
    let a : ℝ := δ / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have hk : 0 < Real.exp a - 1 := by
      have he := Real.exp_lt_exp.mpr ha
      simpa using sub_pos.mpr (by simpa using he : (1 : ℝ) < Real.exp a)
    let t : ℝ := Real.log (Real.exp a - 1)⁻¹
    have hsmall : dist t (t + a) < δ := by
      rw [Real.dist_eq, show t - (t + a) = -a by ring, abs_neg, abs_of_pos ha]
      dsimp [a]
      linarith
    have hlarge := h hsmall
    rw [Real.dist_eq, Real.exp_add] at hlarge
    have ht : Real.exp t = (Real.exp a - 1)⁻¹ := Real.exp_log (inv_pos.mpr hk)
    have hd : (Real.exp a - 1)⁻¹ - (Real.exp a - 1)⁻¹ * Real.exp a = -1 := by
      field_simp [hk.ne'] <;> ring
    rw [ht, hd, abs_neg, abs_one] at hlarge
    exact (lt_irrefl _) hlarge
