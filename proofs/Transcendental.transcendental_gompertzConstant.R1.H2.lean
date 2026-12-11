import OMAReductions.R_Transcendental_transcendental_gompertzConstant_R1

theorem OMA.solution : OMA.R_Transcendental_transcendental_gompertzConstant_R1.H2 := by
  intro x hx halg
  apply hx
  obtain ⟨p, hp0, hpx⟩ := halg
  refine ⟨p.comp (-Polynomial.X), ?_, ?_⟩
  · intro hcomp
    apply hp0
    have h1 := congrArg (fun q => q.comp (-Polynomial.X)) hcomp
    simp only [Polynomial.zero_comp, Polynomial.comp_assoc, Polynomial.neg_comp,
      Polynomial.X_comp, neg_neg, Polynomial.comp_X] at h1
    exact h1
  · rw [Polynomial.aeval_comp]
    simpa only [map_neg, Polynomial.aeval_X] using hpx
