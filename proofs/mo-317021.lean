import OMAStatements.S_mo_317021
import Mathlib

open MeasureTheory Set intervalIntegral Real Filter Topology

theorem OMA.bE_317021 (b t : ℝ) : b * (∫ s in (0 : ℝ)..t, Real.exp (b * s)) = Real.exp (b * t) - 1 := by
  by_cases hb : b = 0
  · subst hb; simp
  · have h := integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (b * s) / b)
      (f' := fun s => Real.exp (b * s)) (a := 0) (b := t)
      (fun x _ => by
        have := ((hasDerivAt_id x).const_mul b).exp.div_const b
        simp only [id, mul_one] at this
        rw [mul_div_cancel_right₀ _ hb] at this
        exact this)
      ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    rw [h]
    field_simp
    simp

theorem OMA.solution : type_of% @OMA.S_mo_317021.main := by
  intro c b f hc hfm hfi hEq
  set E : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (b * s) with hE
  set φ : ℝ → ℝ := fun s => Real.exp (-(b * s)) * f s with hφ
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, φ s with hG
  have hexpc : Continuous fun s : ℝ => Real.exp (b * s) :=
    continuous_exp.comp (continuous_const.mul continuous_id)
  have hEpos : ∀ t, 0 < t → 0 < E t := by
    intro t ht
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hexpc.intervalIntegrable _ _)
      (fun x _ => exp_pos _) ht
  have hEder : ∀ t, HasDerivAt E (Real.exp (b * t)) t := fun t =>
    (hexpc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hEcont : Continuous E := continuous_iff_continuousAt.2 fun t => (hEder t).continuousAt
  have hφi : IntervalIntegrable φ volume 0 1 := by
    have : ContinuousOn (fun s : ℝ => Real.exp (-(b * s))) (uIcc 0 1) :=
      (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
    exact hfi.continuousOn_mul this
  have hGcont : ContinuousOn G (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := φ) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hφi)
    rwa [uIcc_of_le zero_le_one] at this
  -- the relation from the hypothesis
  have hrel : ∀ t ∈ Ioc (0 : ℝ) 1, f t * E t = -(Real.exp (b * t) * G t) := by
    intro t ht
    have h := hEq t ht
    have h1 : (∫ s in (0 : ℝ)..t, c * Real.exp (b * s)) = c * E t := by
      simp only [hE]; exact intervalIntegral.integral_const_mul _ _
    have h2 : (∫ s in (0 : ℝ)..t, c * Real.exp (b * (t - s)) * f s) = c * Real.exp (b * t) * G t := by
      simp only [hG, hφ]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [mul_sub, Real.exp_sub, Real.exp_neg]
      field_simp
    rw [h1, h2] at h
    have : c * (f t * E t + Real.exp (b * t) * G t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hc
    · linarith
  have hform : ∀ t ∈ Ioc (0 : ℝ) 1, f t = -(Real.exp (b * t) * G t) / E t := by
    intro t ht
    rw [eq_div_iff (hEpos t ht.1).ne']
    exact hrel t ht
  -- continuity of f in the open interval
  have hfcont : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt f t := by
    intro t ht
    have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hGat : ContinuousAt G t :=
      hGcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hg : ContinuousAt (fun s => -(Real.exp (b * s) * G s) / E s) t :=
      ((hexpc.continuousAt.mul hGat).neg).div hEcont.continuousAt (hEpos t ht.1).ne'
    refine hg.congr ?_
    filter_upwards [hnhds] with s hs
    exact (hform s ⟨hs.1, hs.2.le⟩).symm
  have hGder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt G (φ t) t := by
    intro t ht
    have hint : IntervalIntegrable φ volume 0 t :=
      hφi.mono_set (by rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl ht.2.le)
    have hmeas : Measurable φ :=
      (continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul hfm
    have hφc : ContinuousAt φ t :=
      (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt.mul (hfcont t ht)
    exact intervalIntegral.integral_hasDerivAt_right hint
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hφc
  set H : ℝ → ℝ := fun t => G t * E t * Real.exp (-(b * t)) with hH
  have hHder : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (-(b * s))) (Real.exp (-(b * t)) * (-(b * 1))) t :=
      (((hasDerivAt_id t).const_mul b).neg).exp
    have hd := ((hGder t ht).mul (hEder t)).mul he
    refine hd.congr_deriv ?_
    have hr := hrel t ⟨ht.1, ht.2.le⟩
    have hb : b * E t = Real.exp (b * t) - 1 := OMA.bE_317021 b t
    have hx : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [hφ, Pi.mul_apply]
    linear_combination (Real.exp (-(b * t))) * (Real.exp (-(b * t))) * hr
      - G t * Real.exp (-(b * t)) * hx - G t * Real.exp (-(b * t)) * hb
  have hHcont : ContinuousOn H (Icc 0 1) :=
    (hGcont.mul hEcont.continuousOn).mul
      (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hH0 : H 0 = 0 := by simp [hH, hG]
  intro t ht
  have hHt : H t = 0 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ => (0 : ℝ)) ht.1
      (hHcont.mono (Icc_subset_Icc le_rfl ht.2))
      (fun x hx => hHder x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
    rw [hH0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hslope
    rcases hslope with h | h
    · exact h
    · exact absurd h ht.1.ne'
  have hGt : G t = 0 := by
    simp only [hH] at hHt
    rcases mul_eq_zero.1 hHt with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact h'
      · exact absurd h' (hEpos t ht.1).ne'
    · exact absurd h (exp_pos _).ne'
  rw [hform t ht, hGt]
  simp
