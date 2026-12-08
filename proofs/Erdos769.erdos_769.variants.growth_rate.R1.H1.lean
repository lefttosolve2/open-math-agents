import OMAReductions.R_Erdos769_erdos_769_variants_growth_rate_R1

/-!
Applies metric completeness of `ℝ` (`cauchySeq_tendsto_of_complete`) to deduce existence of
the limit `γ = lim_{n → ∞} log c(n) / (n * log n)` from the explicit Cauchy bound.
-/

theorem OMA.solution : OMA.R_Erdos769_erdos_769_variants_growth_rate_R1.H1 := by
  rintro ⟨c, hcut, hcauchy⟩
  refine ⟨c, fun n hn => hcut n hn, ?_⟩
  have hcs : CauchySeq (fun n : ℕ => Real.log (c n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN₀⟩ := hcauchy (M + 1) (by omega)
    refine ⟨N₀, fun m hm n hn => lt_of_le_of_lt ?_ hM⟩
    rw [Real.dist_eq, le_div_iff₀ (by positivity)]
    exact_mod_cast hN₀ m hm n hn
  exact cauchySeq_tendsto_of_complete hcs
