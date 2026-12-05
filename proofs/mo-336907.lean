import OMAStatements.S_mo_336907

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn hsize hprob
  have hdiv : tr / n ≤ l / 4 := by
    apply (div_le_iff₀ hn).2
    nlinarith
  have hroot : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    have ha : 0 ≤ tr / n := div_nonneg htr hn.le
    have hb := Real.sq_sqrt ha
    have hc := Real.sq_sqrt hl.le
    have hd := Real.sqrt_nonneg (tr / n)
    have he := Real.sqrt_nonneg l
    nlinarith
  have hdet : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω →
      l / 16 ≤ (s ω) ^ 2 := by
    intro ω hω
    have hs : Real.sqrt l / 4 ≤ s ω := by linarith
    have hs0 : 0 ≤ s ω := by have := Real.sqrt_nonneg l; linarith
    have hlroot := Real.sq_sqrt hl.le
    have hsq : (Real.sqrt l / 4) ^ 2 ≤ (s ω) ^ 2 :=
      (sq_le_sq₀ (by positivity) hs0).2 hs
    nlinarith [hsq]
  refine ⟨hdet, ?_⟩
  apply le_trans (measure_mono ?_) hprob
  intro ω hω
  by_contra hnot
  have hs : Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω := le_of_lt (lt_of_not_ge hnot)
  exact (not_lt_of_ge (hdet ω hs)) hω