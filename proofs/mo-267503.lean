import OMAStatements.S_mo_267503

theorem OMA.solution : type_of% @OMA.S_mo_267503.main := by
  refine ⟨?_, fun hs => ?_⟩
  · have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [div_pow] using this
  · have ht := hs.tendsto_atTop_zero
    have hev := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have h1 := hN (N+1) (by omega)
    have hpos : (0:ℝ) < ((N+1:ℕ):ℝ) + 1 := by positivity
    have h2 : (1:ℝ)/2 ≤ ((N+1:ℕ):ℝ)/(((N+1:ℕ):ℝ)+1) := by
      rw [le_div_iff₀ hpos]
      push_cast
      linarith
    nlinarith
