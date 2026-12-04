import OMAReductions.R_Green40_green_40_R1_H1_R1

-- Step Green40.green_40.R1.H1.R1.H1: hypothesis H1 of reduction Green40.green_40.R1.H1.R1

/-! RESEARCH ATTEMPT (local). Bridge from the natural-number covering bound to the ENNReal limit: for each M, the hypothesis at M+1 gives R and, for r >= R, an N such that every covering finset V of F_2^n (n >= N) has (M+1)*2^n <= |V|*|H(n,r)|; dividing by 2^n gives minDensityFinset n r >= M+1 for all n >= N (le_iInf2, ENNReal.le_div_iff_mul_le), so the liminf f_tilde r >= M+1 > M, which is ENNReal.tendsto_nhds_top_iff_nat. -/

theorem OMA.solution : OMA.R_Green40_green_40_R1_H1_R1.H1 := by
  intro h
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro M
  obtain ⟨R, hR⟩ := h (M + 1)
  filter_upwards [Filter.eventually_ge_atTop R] with r hr
  obtain ⟨N, hN⟩ := hR r hr
  have key : ∀ n, N ≤ n → ((M + 1 : ℕ) : ℝ≥0∞) ≤ Green40.minDensityFinset n r := by
    intro n hn
    unfold Green40.minDensityFinset
    refine le_iInf₂ fun V hV => ?_
    have h1 := hN n hn V hV
    rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
    exact_mod_cast h1
  have hlim : ((M + 1 : ℕ) : ℝ≥0∞) ≤ Green40.f_tilde r := by
    unfold Green40.f_tilde
    exact Filter.le_liminf_of_le (by isBoundedDefault) (Filter.eventually_atTop.2 ⟨N, key⟩)
  calc (M : ℝ≥0∞) < ((M + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.lt_succ_self M
    _ ≤ _ := hlim
