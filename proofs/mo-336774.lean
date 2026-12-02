import OMAStatements.S_mo_336774

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hU h0 hconv hbdd
  have hn : U ∈ nhds (0 : E) := hU.mem_nhds h0
  have habs : Absorbent ℝ U := absorbent_nhds_zero hn
  have hvb : Bornology.IsVonNBounded ℝ U := (NormedSpace.isVonNBounded_iff ℝ).mpr hbdd
  refine ⟨continuous_gauge hconv hn, fun x => ⟨gauge_nonneg x, gauge_eq_zero habs hvb⟩,
    fun r x hr => ?_, fun x y => gauge_add_le hconv habs x y,
    setOfPred_gauge_lt_one_eq_self_of_isOpen hconv h0 hU⟩
  rw [gauge_smul_of_nonneg hr, smul_eq_mul]
