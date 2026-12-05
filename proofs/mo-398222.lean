import OMAStatements.S_mo_398222

open Real Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_398222.main := by
  intro n _ Ω hΩo hΩne hΩb d hd T f g
  have hE : ∀ u : OMA.S_mo_398222.Space n → ℝ, OMA.S_mo_398222.energy Ω u (fun _ => 1) = 0 := by
    intro u
    simp [OMA.S_mo_398222.energy, gradient_fun_const]
  have hEc : ∀ c : ℝ, ∀ v : OMA.S_mo_398222.Space n → ℝ,
      OMA.S_mo_398222.energy Ω (fun _ => c) v = 0 := by
    intro c v
    simp [OMA.S_mo_398222.energy, gradient_fun_const]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, p, hinit, _, hv⟩
    obtain ⟨hcy, hcp, hder⟩ := hv (fun _ => 1) contDiff_const
    set my := OMA.S_mo_398222.moment Ω y (fun _ => 1) with hmy
    set mp := OMA.S_mo_398222.moment Ω p (fun _ => 1) with hmp
    have hd1 : ∀ t ∈ Ioo 0 T, HasDerivAt my (mp t) t := by
      intro t ht
      have := (hder t ht).1
      rw [hE, mul_zero, sub_zero] at this
      exact this
    have hd2 : ∀ t ∈ Ioo 0 T, HasDerivAt mp (-my t) t := by
      intro t ht
      have := (hder t ht).2
      rw [hE, mul_zero, add_zero] at this
      convert this using 1
      simp only [hmy, OMA.S_mo_398222.moment, g, mul_one]
      rw [integral_neg]
    let h : ℝ → ℝ := fun t => my t * cos t - mp t * sin t
    have hT : (0:ℝ) < T := by simp [T]; positivity
    have hc : ContinuousOn h (Icc 0 T) := by
      apply ContinuousOn.sub
      · exact hcy.mul continuous_cos.continuousOn
      · exact hcp.mul continuous_sin.continuousOn
    have hdh : ∀ t ∈ Ioo 0 T, HasDerivAt h 0 t := by
      intro t ht
      have := ((hd1 t ht).mul (hasDerivAt_cos t)).sub ((hd2 t ht).mul (hasDerivAt_sin t))
      exact this.congr_deriv (by ring)
    obtain ⟨c, _, hcz⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hT hc hdh
    have h0 : my 0 = 0 := by
      simp only [hmy, OMA.S_mo_398222.moment, mul_one]
      rw [setIntegral_congr_fun hΩo.measurableSet (g := fun _ => (0:ℝ))]
      · simp
      · intro x hx; exact (hinit x hx).1
    have hpT : mp T = volume.real Ω := by
      simp only [hmp, OMA.S_mo_398222.moment, mul_one]
      rw [setIntegral_congr_fun hΩo.measurableSet (g := fun _ => (1:ℝ))]
      · simp
      · intro x hx; exact (hinit x hx).2
    have hvol : 0 < volume.real Ω :=
      ENNReal.toReal_pos (hΩo.measure_pos volume hΩne).ne' hΩb.measure_lt_top.ne
    have hh0 : h 0 = 0 := by simp [h, h0]
    have hhT : h T = - volume.real Ω := by simp [h, T, hpT]
    rw [hh0, hhT] at hcz
    simp only [sub_zero, neg_div] at hcz
    have := div_pos hvol hT
    linarith
  · intro A
    refine ⟨?_, ?_, ?_⟩
    · intro x _; simp [T]
    · intro t _; exact ⟨contDiffOn_const, contDiffOn_const⟩
    · intro v _
      have hm1 : OMA.S_mo_398222.moment Ω (fun t _ => A * sin t) v
          = fun t => (A * ∫ x in Ω, v x) * sin t := by
        funext t; simp only [OMA.S_mo_398222.moment]; rw [integral_const_mul]; ring
      have hm2 : OMA.S_mo_398222.moment Ω (fun t _ => A * cos t) v
          = fun t => (A * ∫ x in Ω, v x) * cos t := by
        funext t; simp only [OMA.S_mo_398222.moment]; rw [integral_const_mul]; ring
      rw [hm1, hm2]
      refine ⟨by fun_prop, by fun_prop, fun t _ => ⟨?_, ?_⟩⟩
      · rw [hEc, mul_zero, sub_zero]
        refine ((hasDerivAt_sin t).const_mul (A * ∫ x in Ω, v x)).congr_deriv ?_
        show _ = ∫ x in Ω, (A * cos t) * v x
        rw [integral_const_mul]; ring
      · rw [hEc, mul_zero, add_zero]
        refine ((hasDerivAt_cos t).const_mul (A * ∫ x in Ω, v x)).congr_deriv ?_
        show _ = ∫ x in Ω, (-(A * sin t)) * v x
        rw [integral_const_mul]; ring
