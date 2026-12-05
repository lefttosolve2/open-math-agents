import OMAStatements.S_mo_336907

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl _ hn htr hprob
  have hquot : tr / n ≤ l / 4 :=
    (div_le_div_iff₀ hn (by norm_num)).2 (by nlinarith only [htr])
  have hsqrt : Real.sqrt (tr/n) ≤ Real.sqrt l / 2 := by
    calc
      Real.sqrt (tr/n) ≤ Real.sqrt (l/4) := Real.sqrt_le_sqrt hquot
      _ = Real.sqrt l / 2 := by rw [Real.sqrt_div hl.le]; norm_num
  have hthreshold : Real.sqrt l / 4 ≤ Real.sqrt l * (1 - 1/4) - Real.sqrt (tr/n) := by
    linarith only [hsqrt]
  have bound : ∀ ω, Real.sqrt l * (1 - 1/4) - Real.sqrt (tr/n) ≤ s ω →
      l / 16 ≤ (s ω)^2 := by
    intro ω hω
    have hb := hthreshold.trans hω
    have hnon : 0 ≤ Real.sqrt l / 4 := div_nonneg (Real.sqrt_nonneg l) (by norm_num)
    have hsq := (sq_le_sq₀ hnon (hnon.trans hb)).2 hb
    calc
      l / 16 = (Real.sqrt l / 4)^2 := by rw [div_pow, Real.sq_sqrt hl.le]; norm_num
      _ ≤ (s ω)^2 := hsq
  refine ⟨bound, (measure_mono ?_).trans hprob⟩
  intro ω hω
  change (s ω)^2 < l / 16 at hω
  change s ω ≤ Real.sqrt l * (1 - 1/4) - Real.sqrt (tr/n)
  by_contra! hc
  exact (not_lt_of_ge (bound ω hc.le)) hω
