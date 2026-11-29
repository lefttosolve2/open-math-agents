import OMAReductions.R_Erdos647_erdos_647_variants_lim_R1

-- Credit: @Oceanswave
/-! Finite `ciSup` witness extraction and `σ 0 m = m.divisors.card` transfer for
`Erdos647.erdos_647.variants.lim.R1.H1`. -/

open Filter ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R1.H1 := by
  intro h2
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨N, hN⟩ := h2 M
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨m, hmn, hge⟩ := hN n hn
  have hsig : σ 0 m = m.divisors.card := by
    simp [ArithmeticFunction.sigma_apply]
  have hle_sup : σ 0 m + m - n ≤ ⨆ k : Fin n, σ 0 k + (k : ℕ) - n :=
    le_ciSup (f := fun k : Fin n => σ 0 k + (k : ℕ) - n)
      (Set.Finite.bddAbove (Set.finite_range _)) ⟨m, hmn⟩
  have hMle : M ≤ σ 0 m + m - n := by omega
  exact hMle.trans hle_sup
