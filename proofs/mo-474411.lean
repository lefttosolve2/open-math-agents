import OMAStatements.S_mo_474411
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_474411.main := by
  intro g x hg
  have hG : ∀ t, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) t :=
    fun t => (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  constructor
  · rintro ⟨hc, ⟨M, hM⟩, heq⟩
    -- integrability of x on [0, t]
    have hint : ∀ t ∈ Ioc (0 : ℝ) 1, IntervalIntegrable x volume 0 t := by
      intro t ht
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      refine Integrable.of_bound ?_ M ?_
      · exact (hc.mono (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable measurableSet_Ioc
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall (fun s hs => ?_))
        rw [Real.norm_eq_abs]
        exact hM s ⟨hs.1, le_trans hs.2 ht.2⟩
    set X : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, x s with hX
    set G : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, g s with hGdef
    have hXd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt X (x t) t := by
      intro t ht
      have hti : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      refine intervalIntegral.integral_hasDerivAt_right (hint t hti) ?_ ?_
      · exact (hc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
      · exact (hc.mono Ioo_subset_Ioc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
    set φ : ℝ → ℝ := fun u => X u / u - G u with hφ
    have hφd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ 0 t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have h1 := ((hXd t ht).div (hasDerivAt_id t) ht0).sub (hG t)
      have e := heq t ⟨ht.1, ht.2.le⟩
      simp only at e
      refine h1.congr_deriv ?_
      simp only [id]
      field_simp
      field_simp at e
      linarith
    have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, φ t = φ (1 / 2) := by
      intro t ht
      refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs => (hφd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hφd s hs).deriv) ht ⟨by norm_num, by norm_num⟩
    -- continuity of φ at 1 from the left
    have hXc : ContinuousOn X (Icc 0 1) := by
      have h1 : IntervalIntegrable x volume 0 1 := hint 1 ⟨by norm_num, le_rfl⟩
      have h1' : IntegrableOn x (uIcc 0 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact Iff.mpr integrableOn_Icc_iff_integrableOn_Ioc
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1)
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) h1'
      simpa [uIcc_of_le zero_le_one] using this
    have hφc : ContinuousWithinAt φ (Ioo 0 1) 1 := by
      have hX1 : ContinuousWithinAt X (Ioo 0 1) 1 :=
        (hXc 1 ⟨zero_le_one, le_rfl⟩).mono Ioo_subset_Icc_self
      have hG1 : ContinuousWithinAt G (Ioo 0 1) 1 := (hG 1).continuousAt.continuousWithinAt
      exact (hX1.div continuousWithinAt_id one_ne_zero).sub hG1
    have hφ1 : φ 1 = φ (1 / 2) := by
      have hne : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
      have t1 : Filter.Tendsto φ (nhdsWithin 1 (Ioo 0 1)) (nhds (φ 1)) := hφc
      have t2 : Filter.Tendsto φ (nhdsWithin 1 (Ioo 0 1)) (nhds (φ (1 / 2))) := by
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hconst t ht
      exact tendsto_nhds_unique t1 t2
    refine ⟨φ (1 / 2), fun t ht => ?_⟩
    have hφt : φ t = φ (1 / 2) := by
      rcases ht.2.lt_or_eq with h | h
      · exact hconst t ⟨ht.1, h⟩
      · rw [h]; exact hφ1
    have e := heq t ht
    simp only at e
    rw [← hφt]
    simp only [hφ, hX, hGdef]
    linarith
  · rintro ⟨b, hb⟩
    set h : ℝ → ℝ := fun t => t * g t + (∫ s in (0 : ℝ)..t, g s) + b with hh
    have hhc : Continuous h := by
      have : Continuous (fun t => ∫ s in (0 : ℝ)..t, g s) :=
        continuous_iff_continuousAt.mpr (fun t => (hG t).continuousAt)
      exact ((continuous_id.mul hg).add this).add continuous_const
    refine ⟨hhc.continuousOn.congr (fun t ht => hb t ht), ?_, ?_⟩
    · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        hhc.continuousOn
      refine ⟨C, fun t ht => ?_⟩
      rw [hb t ht]
      have := hC t ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs] at this
      exact this
    · intro t ht
      have hcongr : ∫ s in (0 : ℝ)..t, x s = ∫ s in (0 : ℝ)..t, h s := by
        apply intervalIntegral.integral_congr_ae
        refine Filter.Eventually.of_forall (fun s hs => ?_)
        rw [uIoc_of_le ht.1.le] at hs
        exact hb s ⟨hs.1, le_trans hs.2 ht.2⟩
      have hF : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun u => u * (∫ v in (0 : ℝ)..u, g v) + b * u) (h s) s := by
        intro s _
        have := ((hasDerivAt_id s).mul (hG s)).add ((hasDerivAt_id s).const_mul b)
        refine this.congr_deriv ?_
        simp only [hh, id]
        ring
      have hval : ∫ s in (0 : ℝ)..t, h s = t * (∫ v in (0 : ℝ)..t, g v) + b * t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hhc.intervalIntegrable _ _)]
        simp
      rw [hcongr, hval, hb t ht]
      have ht0 : t ≠ 0 := ht.1.ne'
      field_simp
      ring
