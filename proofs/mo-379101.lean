import OMAStatements.S_mo_379101
import Mathlib

open OMA.S_mo_379101

/- TRUE, with C' = 2 C. Put w(t) = (a^2 + exp(-t)) / t^2 and fix T0. Let M be the maximum of
Y / w on [1, T0] (continuous on a compact interval). For T in [1, T0] the hypothesis gives
Y(T) at most C w(T) Y(1) + M / (100 T^2) times the integral of (a^2 + exp(t - T)) w(t) over
[1, T], and that integral is at most 3 (a^2 + exp(-T)) (compare with an explicit antiderivative),
so Y(T) / w(T) is at most C Y(1) + 3 M / 100. At the maximiser this gives M at most
(100 / 97) C Y(1), hence Y(T0) is at most 2 C w(T0) Y(1). -/

lemma hv_cont (α T : ℝ) (hT : 1 ≤ T) :
    ContinuousOn (fun t : ℝ => (α ^ 2 + Real.exp (-(T - t))) * ((α ^ 2 + Real.exp (-t)) / t ^ 2))
      (Set.uIcc 1 T) := by
  intro t ht
  rw [Set.uIcc_of_le hT] at ht
  have h0 : t ^ 2 ≠ 0 := by have := ht.1; positivity
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := exact h0)

lemma hv_kernel (α T : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * ((α ^ 2 + Real.exp (-t)) / t ^ 2)
      ≤ 3 * (α ^ 2 + Real.exp (-T)) := by
  set a := α ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by nlinarith
  set eT := Real.exp (-T) with heT
  have heT0 : 0 < eT := Real.exp_pos _
  let h : ℝ → ℝ := fun t => (a + eT) / t ^ 2 + a * Real.exp (-t) + a * Real.exp (t - T)
  let H : ℝ → ℝ := fun t => -((a + eT) / t) - a * Real.exp (-t) + a * Real.exp (t - T)
  have hpos : ∀ t ∈ Set.uIcc (1 : ℝ) T, 1 ≤ t := by
    intro t ht; rw [Set.uIcc_of_le hT] at ht; exact ht.1
  have hhc : ContinuousOn h (Set.uIcc 1 T) := by
    intro t ht
    have h0 : t ^ 2 ≠ 0 := by have := hpos t ht; positivity
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact h0)
  have hle : ∫ t in (1 : ℝ)..T, (a + Real.exp (-(T - t))) * ((a + Real.exp (-t)) / t ^ 2)
      ≤ ∫ t in (1 : ℝ)..T, h t := by
    apply intervalIntegral.integral_mono_on hT (hv_cont α T hT).intervalIntegrable hhc.intervalIntegrable
    intro t ht
    have ht1 : 1 ≤ t := ht.1
    have ht2 : 0 < t ^ 2 := by positivity
    set u := Real.exp (-t) with hu
    have hv : Real.exp (-(T - t)) = Real.exp (t - T) := by congr 1; ring
    set v := Real.exp (t - T) with hvdef
    have huv : eT = u * v := by rw [heT, hu, hvdef, ← Real.exp_add]; congr 1; ring
    have hu0 : 0 < u := Real.exp_pos _
    have hv0 : 0 < v := Real.exp_pos _
    rw [hv]
    show (a + v) * ((a + u) / t ^ 2) ≤ (a + eT) / t ^ 2 + a * u + a * v
    have e : (a + eT) / t ^ 2 + a * u + a * v - (a + v) * ((a + u) / t ^ 2)
        = ((a - a ^ 2) + (a * u + a * v) * (t ^ 2 - 1)) / t ^ 2 := by
      rw [huv]; field_simp; ring
    have hnum : 0 ≤ (a - a ^ 2) + (a * u + a * v) * (t ^ 2 - 1) := by
      have h1 : 0 ≤ a - a ^ 2 := by nlinarith
      have h2 : 0 ≤ (a * u + a * v) * (t ^ 2 - 1) := by
        apply mul_nonneg (by positivity); nlinarith
      linarith
    have := div_nonneg hnum ht2.le
    linarith
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) T, HasDerivAt H (h t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by have := hpos t ht; linarith
    have d1 : HasDerivAt (fun t : ℝ => -((a + eT) / t)) ((a + eT) / t ^ 2) t := by
      have := ((hasDerivAt_id' t).inv ht0).const_mul (-(a + eT))
      refine this.congr_deriv (by field_simp) |>.congr_of_eventuallyEq ?_
      filter_upwards with x
      simp [div_eq_mul_inv]
      ring
    have d2 : HasDerivAt (fun t : ℝ => a * Real.exp (-t)) (-(a * Real.exp (-t))) t := by
      have := ((hasDerivAt_neg' t).exp).const_mul a
      exact this.congr_deriv (by ring)
    have d3 : HasDerivAt (fun t : ℝ => a * Real.exp (t - T)) (a * Real.exp (t - T)) t := by
      have := (((hasDerivAt_id' t).sub_const T).exp).const_mul a
      exact this.congr_deriv (by ring)
    have := (d1.sub d2).add d3
    exact this.congr_deriv (by simp only [h]; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hhc.intervalIntegrable
  have hval : H T - H 1 ≤ 3 * (a + eT) := by
    simp only [H]
    have hT0 : 0 < T := by linarith
    have h1 : 0 ≤ (a + eT) / T := by positivity
    have h2 : 0 ≤ a * Real.exp (-T) := by positivity
    have h3 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
    have h4 : 0 ≤ a * Real.exp (1 - T) := by positivity
    have h5 : Real.exp (T - T) = 1 := by simp
    have h6 : a * Real.exp (-1) ≤ a := by nlinarith
    rw [h5]
    simp only [div_one]
    nlinarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_379101.main := by
  intro C hC
  refine ⟨2 * C, by linarith, ?_⟩
  intro α hα0 hα1 Y hYc hY0 hhyp T0 hT0
  let w : ℝ → ℝ := fun t => (α ^ 2 + Real.exp (-t)) / t ^ 2
  have hwpos : ∀ t, 1 ≤ t → 0 < w t := by
    intro t ht
    have : 0 < α ^ 2 + Real.exp (-t) := by positivity
    have : 0 < t ^ 2 := by positivity
    positivity
  have hwc : ContinuousOn w (Set.Icc 1 T0) := by
    intro t ht
    have h0 : t ^ 2 ≠ 0 := by have := ht.1; positivity
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := exact h0)
  have hgc : ContinuousOn (fun t => Y t / w t) (Set.Icc 1 T0) :=
    (hYc.mono Set.Icc_subset_Ici_self).div hwc (fun t ht => (hwpos t ht.1).ne')
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hT0) hgc
  set M := Y s / w s with hMdef
  have hM : ∀ t ∈ Set.Icc 1 T0, Y t ≤ M * w t := by
    intro t ht
    have := hmax ht
    simp only [Set.mem_ofPred_eq] at this
    rwa [div_le_iff₀ (hwpos t ht.1)] at this
  have hY1 : 0 ≤ Y 1 := hY0 1 le_rfl
  have hM0 : 0 ≤ M := by
    have := hM 1 ⟨le_rfl, hT0⟩
    have hw1 := hwpos 1 le_rfl
    nlinarith [hY0 1 le_rfl]
  have key : ∀ T ∈ Set.Icc 1 T0, Y T ≤ C * w T * Y 1 + 3 / 100 * M * w T := by
    intro T hT
    have hT1 : 1 ≤ T := hT.1
    have h := hhyp T hT1
    have hI : (∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * Y t)
        ≤ M * (3 * (α ^ 2 + Real.exp (-T))) := by
      have hYcT : ContinuousOn Y (Set.uIcc 1 T) := by
        rw [Set.uIcc_of_le hT1]; exact hYc.mono Set.Icc_subset_Ici_self
      have hi1 : IntervalIntegrable (fun t => (α ^ 2 + Real.exp (-(T - t))) * Y t) MeasureTheory.volume 1 T := by
        apply ContinuousOn.intervalIntegrable
        exact (by fun_prop : Continuous fun t : ℝ => α ^ 2 + Real.exp (-(T - t))).continuousOn.mul hYcT
      have hi2 := ((hv_cont α T hT1).intervalIntegrable (μ := MeasureTheory.volume)).const_mul M
      calc (∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * Y t)
          ≤ ∫ t in (1 : ℝ)..T, M * ((α ^ 2 + Real.exp (-(T - t))) * ((α ^ 2 + Real.exp (-t)) / t ^ 2)) := by
            apply intervalIntegral.integral_mono_on hT1 hi1 hi2
            intro t ht
            have h1 := hM t ⟨ht.1, le_trans ht.2 hT.2⟩
            have h2 : 0 ≤ α ^ 2 + Real.exp (-(T - t)) := by positivity
            have := mul_le_mul_of_nonneg_left h1 h2
            simp only [w] at this
            linarith
        _ = M * ∫ t in (1 : ℝ)..T, (α ^ 2 + Real.exp (-(T - t))) * ((α ^ 2 + Real.exp (-t)) / t ^ 2) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ M * (3 * (α ^ 2 + Real.exp (-T))) :=
            mul_le_mul_of_nonneg_left (hv_kernel α T hα0 hα1 hT1) hM0
    have hT2 : 0 < T ^ 2 := by positivity
    have hc : 0 < 1 / (100 * T ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hI hc.le
    have e : 1 / (100 * T ^ 2) * (M * (3 * (α ^ 2 + Real.exp (-T)))) = 3 / 100 * M * w T := by
      simp only [w]; field_simp
    simp only [w] at e ⊢
    linarith
  have hs1 := key s hs
  have hws := hwpos s hs.1
  have hMb : M ≤ C * Y 1 + 3 / 100 * M := by
    rw [hMdef, div_le_iff₀ hws]
    nlinarith
  have hMb2 : M ≤ 2 * C * Y 1 := by nlinarith
  have hfin := hM T0 ⟨hT0, le_rfl⟩
  have hw0 := hwpos T0 hT0
  have : M * w T0 ≤ 2 * C * Y 1 * w T0 := mul_le_mul_of_nonneg_right hMb2 hw0.le
  simp only [w] at this hfin ⊢
  linarith
