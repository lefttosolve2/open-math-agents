import OMAStatements.S_mo_336774

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U ho h0 hc hb
  have hn := ho.mem_nhds h0
  have ha : Absorbent ℝ U := absorbent_nhds_zero hn
  have hv : Bornology.IsVonNBounded ℝ U := (NormedSpace.isVonNBounded_iff (𝕜 := ℝ)).mpr hb
  exact ⟨continuous_gauge hc hn,
    fun x => ⟨gauge_nonneg x, gauge_eq_zero ha hv⟩,
    fun r x hr => gauge_smul_of_nonneg hr x,
    gauge_add_le hc ha,
    setOfPred_gauge_lt_one_eq_self_of_isOpen hc h0 ho⟩
