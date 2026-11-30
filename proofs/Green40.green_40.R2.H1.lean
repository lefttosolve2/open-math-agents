import OMAReductions.R_Green40_green_40_R2

theorem OMA.solution : OMA.R_Green40_green_40_R2.H1 := by
  intro h
  apply ENNReal.tendsto_nhds_top
  intro M
  obtain ⟨R, hR⟩ := h (M + 1)
  filter_upwards [Filter.eventually_ge_atTop R] with r hr
  obtain ⟨N, hN⟩ := hR r hr
  have key : ((M + 1 : ℕ) : ENNReal) ≤ Green40.f r := by
    unfold Green40.f
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    unfold Green40.minDensity
    refine le_iInf₂ fun V hV => ?_
    have hb := hN n hn V hV
    have h2 : (2 ^ n : ENNReal) ≠ 0 := by positivity
    have h3 : (2 ^ n : ENNReal) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h3)]
    exact_mod_cast hb
  calc (M : ENNReal) < ((M + 1 : ℕ) : ENNReal) := by exact_mod_cast Nat.lt_succ_self M
    _ ≤ _ := key
