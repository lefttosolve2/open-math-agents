import OMAStatements.S_mo_336907

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn h4 hμ
  have hsl : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  have hq : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    have : tr / n ≤ (Real.sqrt l / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hl.le, div_le_iff₀ hn]
      linarith
    calc Real.sqrt (tr / n) ≤ Real.sqrt ((Real.sqrt l / 2) ^ 2) := Real.sqrt_le_sqrt this
      _ = Real.sqrt l / 2 := Real.sqrt_sq (by positivity)
  have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  have key : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω → l / 16 ≤ (s ω) ^ 2 := by
    intro ω hω
    have h1 : Real.sqrt l / 4 ≤ s ω := by linarith
    have h2 : (Real.sqrt l / 4) ^ 2 ≤ (s ω) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [h2, hsq]
  refine ⟨key, le_trans (measure_mono ?_) hμ⟩
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hc
  exact absurd (key ω (le_of_lt (lt_of_not_ge hc))) (not_le.mpr hω)
