import OMAStatements.S_mo_298936

open OMA.S_mo_298936 MeasureTheory Set

private lemma impulse_derivative (ε t : ℝ) :
    HasDerivAt (kernel ε)
      (-ε * (kernel ε t).1 + (kernel ε t).2, -ε * (kernel ε t).2) t := by
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-ε*s)) ((-ε) * Real.exp (-ε*t)) t := by
    convert (((hasDerivAt_id t).const_mul (-ε)).exp) using 1 <;>
      simp only [id_eq, mul_one] <;> ring
  have h := ((hasDerivAt_id t).mul he).prodMk he
  convert h using 1
  · funext s
    rfl
  · apply Prod.ext
    · change -ε * (t * Real.exp (-ε*t)) + Real.exp (-ε*t) =
        1 * Real.exp (-ε*t) + t * (-ε * Real.exp (-ε*t))
      ring
    · rfl

private lemma local_bound (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Integrable f)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖response ε f t‖ ≤ ∫ s in 0..t, |f s| := by
  have comp_bound (g : ℝ → ℝ) (hg : Continuous g) (hb : ∀ u ∈ Icc (0:ℝ) 1, ‖g u‖ ≤ 1) :
      ‖∫ s in 0..t, f s * g (t-s)‖ ≤ ∫ s in 0..t, |f s| := by
    have hc : Continuous (fun s : ℝ ↦ g (t-s)) := hg.comp (by fun_prop)
    have hi := (hf.intervalIntegrable (a := 0) (b := t)).mul_continuousOn hc.continuousOn
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    refine intervalIntegral.integral_mono_on ht.1 hi.norm
      (hf.norm.intervalIntegrable : IntervalIntegrable (fun s ↦ |f s|) volume 0 t) ?_
    intro s hs
    have hx : t-s ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht.2]⟩
    rw [norm_mul, ← mul_one |f s|, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb _ hx) (abs_nonneg _)
  rw [response, Prod.norm_def]
  have he (u : ℝ) (hu : 0 ≤ u) : Real.exp (-ε*u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hc1 : Continuous (fun u : ℝ ↦ u * Real.exp (-ε*u)) := by fun_prop
  have hc2 : Continuous (fun u : ℝ ↦ Real.exp (-ε*u)) := by fun_prop
  refine max_le (comp_bound _ hc1 ?_) (comp_bound _ hc2 ?_)
  · intro u hu
    rw [Real.norm_of_nonneg (mul_nonneg hu.1 (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_right hu.1 (he u hu.1)).trans hu.2
  · intro u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact he u hu.1

private lemma input_nonnegative (s : ℝ) : 0 ≤ input s := by
  by_cases hs : s ∈ Ioc (0:ℝ) 1 <;> simp [input, indicator_of_mem, indicator_of_notMem, hs]

theorem OMA.solution : type_of% @OMA.S_mo_298936.main := by
  refine ⟨fun ε hε ↦ ⟨by simp [kernel], impulse_derivative ε, local_bound ε hε⟩,
    ?_, ?_, ?_⟩
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by simp [Real.volume_Ioc]))
  · simp_rw [abs_of_nonneg (input_nonnegative _)]
    unfold input
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    rw [inter_eq_left.mpr (fun x hx ↦ hx.1)]
    norm_num [setIntegral_const, measureReal_def, Real.volume_Ioc]
  · intro K
    let t := 2 + max K 0 / Real.exp (-1)
    have ht : 1 < t := by dsimp [t]; linarith [div_nonneg (le_max_right K 0) (Real.exp_pos (-1)).le]
    have ht0 : 0 < t := by linarith
    let ε : ℝ := 1/t
    have hε : 0 < ε := by dsimp [ε]; positivity
    refine ⟨ε, t, hε, ht, ?_⟩
    let g : ℝ → ℝ := fun s ↦ (t-s) * Real.exp (-ε * (t-s))
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hval : (response ε input t).1 = ∫ s in (0:ℝ)..1, g s := by
      change (∫ s in (0:ℝ)..t, input s * g s) = _
      rw [← intervalIntegral.integral_indicator (f := g) (by exact ⟨zero_le_one, ht.le⟩)]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with s hs
      rw [uIoc_of_le ht0.le] at hs
      by_cases h1 : s ≤ 1 <;> simp [input, hs.1, h1]
    have hbound : (t-1) * Real.exp (-1) ≤ ∫ s in (0:ℝ)..1, g s := by
      have hc : (∫ _ in (0:ℝ)..1, (t-1) * Real.exp (-1)) = (t-1) * Real.exp (-1) := by simp
      rw [← hc]
      refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const)
        (hg.intervalIntegrable 0 1) ?_
      intro s hs
      have hτ : t-1 ≤ t-s := by linarith [hs.2]
      have hExp : Real.exp (-1) ≤ Real.exp (-ε*(t-s)) := by
        apply Real.exp_le_exp.mpr
        have heq : ε*t = 1 := by dsimp [ε]; field_simp
        have hmul := mul_nonneg hε.le hs.1
        nlinarith
      exact mul_le_mul hτ hExp (Real.exp_pos _).le (by linarith)
    have hK : K < (t-1)*Real.exp (-1) := by
      have h := Real.exp_pos (-1)
      have hdiv : (max K 0 / Real.exp (-1)) * Real.exp (-1) = max K 0 :=
        div_mul_cancel₀ _ h.ne'
      dsimp [t]
      nlinarith [le_max_left K 0]
    rw [Prod.norm_def, hval]
    exact (hK.trans_le hbound).trans_le ((le_abs_self _).trans (le_max_left _ _))
