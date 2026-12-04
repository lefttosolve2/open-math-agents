import OMAStatements.S_mo_336907

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω _ μ s l tr n p hl htr hn htrace htail
  have hratio : tr / n ≤ l / 4 := by
    apply (div_le_iff₀ hn).2
    linarith only [htrace]
  have hsqrt_four : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]
  have hroot : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by
    calc
      Real.sqrt (tr / n) ≤ Real.sqrt (l / 4) := Real.sqrt_le_sqrt hratio
      _ = Real.sqrt l / 2 := by rw [Real.sqrt_div hl.le, hsqrt_four]
  have hthreshold :
      Real.sqrt l / 4 ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) := by
    linarith only [hroot]
  have hsquare (ω : Ω)
      (hs : Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω) :
      l / 16 ≤ (s ω) ^ 2 := by
    calc
      l / 16 = (Real.sqrt l / 4) ^ 2 := by nlinarith only [Real.sq_sqrt hl.le]
      _ ≤ (s ω) ^ 2 := pow_le_pow_left₀ (by positivity) (hthreshold.trans hs) 2
  refine ⟨hsquare, le_trans (MeasureTheory.measure_mono ?_) htail⟩
  intro ω hω
  change (s ω) ^ 2 < l / 16 at hω
  change s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n)
  exact (lt_of_not_ge fun hs => (not_lt_of_ge (hsquare ω hs)) hω).le
