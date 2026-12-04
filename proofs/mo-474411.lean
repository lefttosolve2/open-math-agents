import OMAStatements.S_mo_474411

/-!
# Characterization of bounded continuous solutions to `x(t) - (1/t) ∫_0^t x(s) ds = t g(t)`

-- Credit: @Oceanswave

Let `G t = ∫ s in 0..t, g s`. If `x` is bounded and continuous on `(0, 1]` and satisfies the
integral equation, then `x` is interval-integrable on `[0, t]` for every `t ∈ (0, 1]`, so
`F t = ∫ s in 0..t, x s` is continuous on `[0, 1]` with `F' = x` on `(0, 1)`. Hence
`H t = F t / t - G t` has zero derivative on `(0, 1)` and is constant on `(0, 1]` by MVT,
giving `x t = t * g t + G t + b`. Conversely, any such `x` agrees on `(0, 1]` with the
continuous function `y t = t * g t + G t + b`, whose primitive `P s = s * G s + b * s` gives
`∫ s in 0..t, x s = t * (G t + b)` by FTC.
-/

open MeasureTheory Set OMA.S_mo_474411

theorem OMA.solution : type_of% @OMA.S_mo_474411.main := by
  intro g x hg
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hG_cont : Continuous G :=
    continuous_iff_continuousAt.mpr (fun t => (hG_deriv t).continuousAt)
  constructor
  · rintro ⟨hx_cont, ⟨M, hM⟩, hxeq⟩
    have hx_int : ∀ t ∈ Ioc (0 : ℝ) 1, IntervalIntegrable x volume 0 t := by
      intro t ht
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le]
      refine ⟨(hx_cont.mono (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable measurableSet_Ioc,
        HasFiniteIntegral.restrict_of_bounded M measure_Ioc_lt_top
          (ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_))⟩
      simpa only [Real.norm_eq_abs] using hM s ⟨hs.1, hs.2.trans ht.2⟩
    let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, x s
    have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval'
        (hx_int 1 ⟨zero_lt_one, le_rfl⟩) left_mem_uIcc
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x t) t := by
      intro t ht
      have hmem : Ioo (0 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ht
      have hx_at : ContinuousAt x t := (hx_cont.mono Ioo_subset_Ioc_self).continuousAt hmem
      have hx_sm : StronglyMeasurableAtFilter x (nhds t) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hx_cont.mono Ioo_subset_Ioc_self) t ht
      exact intervalIntegral.integral_hasDerivAt_right (hx_int t ⟨ht.1, ht.2.le⟩) hx_sm hx_at
    let H : ℝ → ℝ := fun t => F t / t - G t
    have hH_cont : ContinuousOn H (Ioc (0 : ℝ) 1) :=
      ((hF_cont.mono Ioc_subset_Icc_self).div continuousOn_id
        (fun t ht => ht.1.ne')).sub hG_cont.continuousOn
    have hH_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hd1 : HasDerivAt (fun s => F s / s) ((x t * t - F t * 1) / t ^ 2) t :=
        (hF_deriv t ht).div (hasDerivAt_id t) ht0
      have hsimp : (x t * t - F t * 1) / t ^ 2 = g t := by
        calc
          (x t * t - F t * 1) / t ^ 2 = (x t - F t / t) / t := by
            field_simp
          _ = (t * g t) / t := by rw [hxeq t ⟨ht.1, ht.2.le⟩]
          _ = g t := mul_div_cancel_left₀ (g t) ht0
      rw [hsimp] at hd1
      have hd2 := hd1.sub (hG_deriv t)
      rwa [sub_self] at hd2
    refine ⟨H 1, fun t ht => ?_⟩
    have hHt : H t = H 1 := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rfl
      · have hsub : Icc t 1 ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
        obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope H (fun _ => (0 : ℝ)) hlt
          (hH_cont.mono hsub) (fun s hs => hH_deriv s ⟨lt_trans ht.1 hs.1, hs.2⟩)
        have hnum : H 1 - H t = 0 :=
          (div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
        linarith
    have hFt : F t / t = G t + H 1 := by
      change F t / t - G t = H 1 at hHt
      linarith
    have hxEq := hxeq t ht
    change x t - F t / t = t * g t at hxEq
    linarith
  · rintro ⟨b, hxb⟩
    let y : ℝ → ℝ := fun t => t * g t + G t + b
    have hy_cont : Continuous y := ((continuous_id.mul hg).add hG_cont).add continuous_const
    refine ⟨hy_cont.continuousOn.congr (fun t ht => hxb t ht), ?_, ?_⟩
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont.continuousOn
      refine ⟨M, fun t ht => ?_⟩
      rw [hxb t ht, ← Real.norm_eq_abs]
      exact hM t (Ioc_subset_Icc_self ht)
    · intro t ht
      have hint_eq : (∫ s in (0 : ℝ)..t, x s) = ∫ s in (0 : ℝ)..t, y s := by
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
        exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => hxb s ⟨hs.1, hs.2.trans ht.2⟩)
      let P : ℝ → ℝ := fun s => s * G s + b * s
      have hP_deriv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt P (y s) s := by
        intro s _
        have hd : HasDerivAt P (1 * G s + s * g s + b * 1) s :=
          ((hasDerivAt_id s).mul (hG_deriv s)).add ((hasDerivAt_id s).const_mul b)
        convert hd using 1
        dsimp only [y]
        ring
      have hint_y : (∫ s in (0 : ℝ)..t, y s) = t * (G t + b) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv (hy_cont.intervalIntegrable 0 t)]
        dsimp only [P]
        ring
      rw [hint_eq, hint_y, mul_div_cancel_left₀ (G t + b) ht.1.ne', hxb t ht]
      dsimp only [G]
      ring
