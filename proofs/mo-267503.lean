import OMAStatements.S_mo_267503

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  refine ⟨?_, ?_⟩
  · have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine this.congr (fun n => ?_)
    push_cast; rw [div_pow, one_pow]
  · intro hs
    have h0 := hs.tendsto_atTop_zero
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ)/((n : ℝ)+1))^2) Filter.atTop (nhds (1^2)) :=
      (tendsto_natCast_div_add_atTop (1:ℝ)).pow 2
    have := tendsto_nhds_unique h0 h1
    norm_num at this
