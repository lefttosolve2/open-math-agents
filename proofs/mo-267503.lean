import OMAStatements.S_mo_267503

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  constructor
  · have := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)).comp_injective
      (add_left_injective 1)
    refine this.congr fun n => ?_
    simp [div_pow]
  · intro h
    have h0 := h.tendsto_atTop_zero
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1)) ^ 2) Filter.atTop (nhds 1) := by
      have : Filter.Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) :=
        tendsto_natCast_div_add_atTop 1
      simpa using this.pow 2
    have := tendsto_nhds_unique h0 h1
    norm_num at this
