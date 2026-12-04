import OMAStatements.S_mo_474411

open MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_474411.main := by
  intro g x hg
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t))
      hg.continuousAt
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr fun t => (hG_deriv t).continuousAt
  constructor
  · rintro ⟨hx_cont, ⟨M, hM⟩, heq⟩
    have hx_int : ∀ t ∈ Ioc (0 : ℝ) 1, IntervalIntegrable x volume 0 t := by
      intro t ht
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht.2
      have hmeas : AEStronglyMeasurable x (volume.restrict (Ioc 0 t)) :=
        (hx_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc
      have hfin : volume (Ioc (0 : ℝ) t) ≠ ⊤ := measure_Ioc_lt_top.ne
      refine (integrableOn_const (hs := hfin) (C := M)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa [Real.norm_eq_abs] using hM s (hsub hs)
    let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, x s
    let h : ℝ → ℝ := fun t => F t / t - G t
    have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h 0 t := by
      intro t ht
      have ht_mem : t ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self ht
      have hIoc_nhds : Ioc (0 : ℝ) 1 ∈ 𝓝 t :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self
      have hx_contAt : ContinuousAt x t := hx_cont.continuousAt hIoc_nhds
      have hx_meas : StronglyMeasurableAtFilter x (𝓝 t) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hx_cont.mono Ioo_subset_Ioc_self) t ht
      have hF_deriv : HasDerivAt F (x t) t :=
        intervalIntegral.integral_hasDerivAt_right (hx_int t ht_mem) hx_meas hx_contAt
      have hdiv : HasDerivAt (fun s => F s / s) ((x t * t - F t * 1) / t ^ 2) t :=
        hF_deriv.div (hasDerivAt_id t) ht.1.ne'
      have hsub : HasDerivAt h ((x t * t - F t * 1) / t ^ 2 - g t) t :=
        hdiv.sub (hG_deriv t)
      have hval : (x t * t - F t * 1) / t ^ 2 - g t = 0 := by
        have hqt := heq t ht_mem
        have htne : t ≠ 0 := ht.1.ne'
        field_simp [htne] at hqt ⊢
        linarith
      rwa [hval] at hsub
    have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, h t = h (1 / 2) := by
      intro t ht
      have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      have hdiff : DifferentiableOn ℝ h (Ioo 0 1) :=
        fun s hs => (hh_deriv s hs).differentiableAt.differentiableWithinAt
      have hderiv0 : ∀ s ∈ Ioo (0 : ℝ) 1, deriv h s = 0 :=
        fun s hs => (hh_deriv s hs).deriv
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0 ht hhalf
    let b : ℝ := h (1 / 2)
    have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, x t = t * g t + G t + b := by
      intro t ht
      have hqt := heq t (Ioo_subset_Ioc_self ht)
      have hbt : F t / t - G t = b := hconst t ht
      linarith
    refine ⟨b, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | htlt
    · have : NeBot (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)) := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
        norm_num
      have hlim1 : Tendsto x (𝓝[Ioo 0 1] 1) (𝓝 (x 1)) :=
        (hx_cont 1 (by norm_num : (1 : ℝ) ∈ Ioc 0 1)).mono_left
          (nhdsWithin_mono 1 Ioo_subset_Ioc_self)
      have hrhs_cont : Continuous (fun s : ℝ => s * g s + G s + b) := by
        fun_prop
      have hlim2 : Tendsto (fun s : ℝ => s * g s + G s + b)
          (𝓝[Ioo 0 1] 1) (𝓝 (1 * g 1 + G 1 + b)) :=
        hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : x =ᶠ[𝓝[Ioo 0 1] 1] (fun s : ℝ => s * g s + G s + b) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hIoo s hs
      exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)
    · exact hIoo t ⟨ht.1, htlt⟩
  · rintro ⟨b, hxb⟩
    let rhs : ℝ → ℝ := fun t => t * g t + G t + b
    have hrhs_cont : Continuous rhs := by
      dsimp [rhs]
      fun_prop
    refine ⟨?_, ?_, ?_⟩
    · exact hrhs_cont.continuousOn.congr hxb
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hrhs_cont.continuousOn (s := Icc (0 : ℝ) 1))
      refine ⟨M, fun t ht => ?_⟩
      rw [hxb t ht]
      simpa [Real.norm_eq_abs] using hM t (Ioc_subset_Icc_self ht)
    · intro t ht
      have hcongr : (∫ s in (0 : ℝ)..t, x s) = ∫ s in (0 : ℝ)..t, rhs s := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with s hs
        rw [Set.uIoc_of_le ht.1.le] at hs
        exact hxb s (Ioc_subset_Ioc_right ht.2 hs)
      have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u => u * G u + b * u) (rhs s) s := by
        intro s _
        have h1 : HasDerivAt (fun u => u * G u) (1 * G s + s * g s) s :=
          (hasDerivAt_id s).mul (hG_deriv s)
        have h2 : HasDerivAt (fun u => b * u) (b * 1) s :=
          (hasDerivAt_id s).const_mul b
        have h3 := h1.add h2
        have hval : 1 * G s + s * g s + b * 1 = rhs s := by
          dsimp [rhs]
          ring
        rwa [hval] at h3
      have hint_val : (∫ s in (0 : ℝ)..t, rhs s) = t * G t + b * t := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hrhs_cont.intervalIntegrable 0 t)]
        simp [G]
      rw [hcongr, hint_val, hxb t ht]
      have htne : t ≠ 0 := ht.1.ne'
      field_simp [htne]
      ring
