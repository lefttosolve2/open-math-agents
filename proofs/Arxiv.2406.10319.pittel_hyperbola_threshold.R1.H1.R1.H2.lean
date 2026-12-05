import OMAReductions.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1_H1_R1

-- Step Arxiv.2406.10319.pittel_hyperbola_threshold.R1.H1.R1.H2: hypothesis H2 of reduction Arxiv.2406.10319.pittel_hyperbola_threshold.R1.H1.R1
-- Credit: @markgoho
-- H2 := ∀ (η η' : ℝ), 0 < η → 0 < η' → η' ≤ η → ∀ (n : ℕ) (ε : ℝ),     (⨆ p : {p : unitInterval // (9 / 4 : ℝ) * (1 + η) * (Real.log n) ^ 2 / n ≤ (p : ℝ)},       marketLaw n p.1 (hyperbolaEvent n p.1 ε)ᶜ) ≤     (⨆ p : {p : unitInterval // (9 / 4 : ℝ) * (1 + η') * (Real.log n) ^ 2 / n ≤ (p : ℝ)},       marketLaw n p.1 (hyperbolaEvent n p.1 ε)ᶜ)

theorem OMA.solution : OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1_H1_R1.H2 := by
  exact OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1_H1_R1.iSup_mono_bridge
