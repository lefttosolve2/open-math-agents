import OMAStatements.S_mo_431967

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf hnonneg x hx
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp 1 * f t ≤ f t * Real.exp (Real.exp (x * t)) := by
    intro t ht
    have hxt : 0 ≤ x * t := mul_nonneg hx ht.1
    have hexp : 1 ≤ Real.exp (x * t) := Real.one_le_exp hxt
    have heexp : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := Real.exp_le_exp.mpr hexp
    have hft : 0 ≤ f t := hnonneg t ht
    nlinarith
  have hint1 : IntervalIntegrable (fun t => Real.exp 1 * f t) MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hint2 : IntervalIntegrable (fun t => f t * Real.exp (Real.exp (x * t))) MeasureTheory.volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 hle
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono
