import OMAStatements.S_mo_317021

/-!
# Uniqueness for the Volterra integral equation with nonzero exponential kernel

-- Credit: @Oceanswave

Setting `I t = ∫ s in 0..t, exp (-b * s)` and `u t = ∫ s in 0..t, exp (-b * s) * f s`, the
reflection substitution `s ↦ t - s` gives `∫ s in 0..t, exp (b * s) = exp (b * t) * I t`.
Cancelling the nonzero factor `c * exp (b * t)` simplifies the Volterra equation on `(0, 1]` to
`f t * I t + u t = 0`. Since `I > 0` on `(0, 1]` and `u` is continuous on `[0, 1]`, `f` agrees
with the continuous function `-u / I` on `(0, 1)`. By FTC, `I * u` has derivative
`exp (-b * x) * (f x * I x + u x) = 0` on `(0, 1)`, so MVT on `[0, t]` yields `I t * u t = 0`,
hence `u t = 0` and `f t = 0` for all `t ∈ (0, 1]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro c b f hc hmeas hint hvol
  let I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (-b * s)
  let u : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (-b * s) * f s
  have hI_rel : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, Real.exp (b * s)) = Real.exp (b * t) * I t := by
    intro t
    have hsub : (∫ s in (0 : ℝ)..t, Real.exp (b * (t - s))) =
        ∫ s in (0 : ℝ)..t, Real.exp (b * s) := by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left (fun s => Real.exp (b * s)) t
          (a := (0 : ℝ)) (b := t))
    rw [← hsub]
    have hfun : (fun s => Real.exp (b * (t - s))) =
        fun s => Real.exp (b * t) * Real.exp (-b * s) := by
      ext s
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t * I t + u t = 0 := by
    intro t ht
    have hvt := hvol t ht
    have h1 : (∫ s in (0 : ℝ)..t, c * Real.exp (b * s)) = c * (Real.exp (b * t) * I t) := by
      rw [intervalIntegral.integral_const_mul, hI_rel t]
    have h2 : (∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s) =
        (c * Real.exp (b * t)) * u t := by
      have hfun : (fun s => c * Real.exp (b * (t - s)) * f s) =
          fun s => (c * Real.exp (b * t)) * (Real.exp (-b * s) * f s) := by
        ext s
        have hexp : Real.exp (b * (t - s)) = Real.exp (b * t) * Real.exp (-b * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [h1, h2] at hvt
    have hfac : (c * Real.exp (b * t)) * (f t * I t + u t) = 0 := by
      calc
        (c * Real.exp (b * t)) * (f t * I t + u t) =
            f t * (c * (Real.exp (b * t) * I t)) + (c * Real.exp (b * t)) * u t := by ring
        _ = 0 := hvt
    have hne : c * Real.exp (b * t) ≠ 0 := mul_ne_zero hc (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp hfac).resolve_left hne
  have hexp_cont : Continuous (fun s : ℝ => Real.exp (-b * s)) := by fun_prop
  have hI_pos : ∀ t : ℝ, 0 < t → 0 < I t := by
    intro t ht
    exact intervalIntegral.integral_pos ht hexp_cont.continuousOn
      (fun s _ => (Real.exp_pos (-b * s)).le)
      ⟨0, ⟨le_rfl, ht.le⟩, Real.exp_pos _⟩
  have hI_deriv : ∀ x : ℝ, HasDerivAt I (Real.exp (-b * x)) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hexp_cont.intervalIntegrable 0 x)
      hexp_cont.stronglyMeasurable.stronglyMeasurableAtFilter hexp_cont.continuousAt
  have hI_cont : Continuous I :=
    continuous_iff_continuousAt.mpr (fun x => (hI_deriv x).continuousAt)
  have hu_int : IntervalIntegrable (fun s => Real.exp (-b * s) * f s) MeasureTheory.volume 0 1 :=
    hint.continuousOn_mul hexp_cont.continuousOn
  have hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hu_int Set.left_mem_uIcc
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
  let g : ℝ → ℝ := fun s => -u s / I s
  have hg_cont : ContinuousOn g (Set.Ioo (0 : ℝ) 1) :=
    (hu_cont.mono Set.Ioo_subset_Icc_self).neg.div hI_cont.continuousOn
      (fun s hs => (hI_pos s hs.1).ne')
  have hf_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, f s = g s := by
    intro s hs
    dsimp only [g]
    rw [eq_div_iff (hI_pos s hs.1).ne']
    linarith [heq s ⟨hs.1, hs.2.le⟩]
  have hprod_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s => I s * u s) 0 x := by
    intro x hx
    have hopen : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds hx
    have hg_at : ContinuousAt g x := hg_cont.continuousAt hopen
    have hev : f =ᶠ[nhds x] g := Filter.eventuallyEq_of_mem hopen hf_eq
    have hf_at : ContinuousAt f x := hg_at.congr hev.symm
    have huf_at : ContinuousAt (fun s => Real.exp (-b * s) * f s) x :=
      hexp_cont.continuousAt.mul hf_at
    have hx_int :
        IntervalIntegrable (fun s => Real.exp (-b * s) * f s) MeasureTheory.volume 0 x :=
      hu_int.mono_set (by
        rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact Set.Icc_subset_Icc_right hx.2.le)
    have hsm : StronglyMeasurableAtFilter (fun s => Real.exp (-b * s) * f s) (nhds x) :=
      (hexp_cont.measurable.mul hmeas).stronglyMeasurable.stronglyMeasurableAtFilter
    have hu_deriv : HasDerivAt u (Real.exp (-b * x) * f x) x :=
      intervalIntegral.integral_hasDerivAt_right hx_int hsm huf_at
    have hprod := (hI_deriv x).mul hu_deriv
    have hzero : Real.exp (-b * x) * u x + I x * (Real.exp (-b * x) * f x) = 0 := by
      calc
        Real.exp (-b * x) * u x + I x * (Real.exp (-b * x) * f x) =
            Real.exp (-b * x) * (f x * I x + u x) := by ring
        _ = Real.exp (-b * x) * 0 := by rw [heq x ⟨hx.1, hx.2.le⟩]
        _ = 0 := mul_zero _
    rwa [hzero] at hprod
  intro t ht
  have hIu_cont : ContinuousOn (fun s => I s * u s) (Set.Icc 0 t) :=
    hI_cont.continuousOn.mul (hu_cont.mono (Set.Icc_subset_Icc_right ht.2))
  obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun s => I s * u s) (fun _ => (0 : ℝ)) ht.1
    hIu_cont (fun x hx => hprod_deriv x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
  have hI0 : I 0 = 0 := intervalIntegral.integral_same
  have hu0 : u 0 = 0 := intervalIntegral.integral_same
  rw [hI0, hu0, mul_zero, sub_zero, sub_zero] at hξ
  have hIu : I t * u t = 0 := (div_eq_zero_iff.mp hξ.symm).resolve_right ht.1.ne'
  have hut : u t = 0 := (mul_eq_zero.mp hIu).resolve_left (hI_pos t ht.1).ne'
  have hft : f t * I t = 0 := by linarith [heq t ht, hut]
  exact (mul_eq_zero.mp hft).resolve_right (hI_pos t ht.1).ne'
