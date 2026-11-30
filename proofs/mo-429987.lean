import OMAStatements.S_mo_429987
import Mathlib

open MeasureTheory Set Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429987.main) := by
  rintro ⟨k, hk, ⟨x0, hx0, hne⟩, T, hT, hN⟩
  obtain ⟨K, hKc, hK, M, hKM⟩ : ∃ K : ℝ → ℝ, Continuous K ∧ (∀ y ∈ Icc (0:ℝ) 1, K y = k y) ∧
      ∃ M, ∀ y, ‖K y‖ ≤ M := by
    have hc : ContinuousOn k (Icc 0 1) := (hk 0).continuousOn
    have hm : ∀ y : ℝ, max 0 (min y 1) ∈ Icc (0:ℝ) 1 := fun y =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨fun y => k (max 0 (min y 1)), hc.comp_continuous (by fun_prop) hm, fun y hy => ?_,
      M, fun y => hM _ (hm y)⟩
    simp only [min_eq_left hy.2, max_eq_right hy.1]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hKM 0)
  have key : ∀ (h : Lp ℝ 2 (volume.restrict (Icc (0:ℝ) 1))) (G : ℝ → ℝ),
      h =ᵐ[volume.restrict (Icc (0:ℝ) 1)] G → ∀ x ∈ Icc (0:ℝ) 1,
      (∫ s in (0:ℝ)..x, k (x - s) * h s) = ∫ s in (0:ℝ)..x, K (x - s) * G s := by
    intro h G hG x hx
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hx.1]
    have hsub : Ioc 0 x ⊆ Icc (0:ℝ) 1 := fun s hs => ⟨hs.1.le, hs.2.trans hx.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG,
      ae_restrict_mem measurableSet_Ioc] with s h1 h2
    have : x - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [h2.2], by linarith [h2.1, hx.2]⟩
    rw [h1, hK _ this]
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ, ∀ x, F x = ∫ s in (0:ℝ)..x, K (x - s) * K (1 - s) :=
    ⟨_, fun _ => rfl⟩
  have hF : Continuous F := by
    rw [funext hFdef]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x s => K (x - s) * K (1 - s)) (by unfold Function.uncurry; fun_prop) continuous_id
  have hpos : 0 < F 1 := by
    rw [hFdef]
    refine intervalIntegral.integral_pos one_pos (by fun_prop) (fun s _ => mul_self_nonneg _)
      ⟨1 - x0, ⟨by linarith [hx0.2], by linarith [hx0.1]⟩, ?_⟩
    simp only [sub_sub_cancel, hK x0 hx0]
    exact mul_self_pos.2 hne
  have hgm : MemLp (fun s => K (1 - s)) 2 (volume.restrict (Icc (0:ℝ) 1)) :=
    MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) M (ae_of_all _ fun s => hKM _)
  obtain ⟨g, hg⟩ : ∃ g : Lp ℝ 2 (volume.restrict (Icc (0:ℝ) 1)),
      g =ᵐ[volume.restrict (Icc (0:ℝ) 1)] fun s => K (1 - s) := ⟨_, hgm.coeFn_toLp⟩
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1
    (hF.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos)) :
      ∀ᶠ x in 𝓝 (1:ℝ), F 1 / 2 < F x)
  have h2 : ∀ᶠ e in 𝓝 (0:ℝ), M * Real.sqrt e * ‖g‖ < F 1 / 2 :=
    (show Continuous (fun e : ℝ => M * Real.sqrt e * ‖g‖) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos hpos))
  obtain ⟨e, ⟨heδ, he1, hesm⟩, he0 : 0 < e⟩ :=
    ((((gt_mem_nhds hδ).and ((gt_mem_nhds one_pos).and h2)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  have hS : Icc (1 - e) 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (by linarith) le_rfl
  have hvol : (volume.restrict (Icc (0:ℝ) 1)).real (Icc (1 - e) 1) = e := by
    simp only [Measure.real, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hS,
      Real.volume_Icc, sub_sub_cancel, ENNReal.toReal_ofReal he0.le]
  obtain ⟨f, hfdef⟩ : ∃ f : Lp ℝ 2 (volume.restrict (Icc (0:ℝ) 1)),
      f = indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (1 - e) 1))
        (measure_ne_top _ _) (1:ℝ) := ⟨_, rfl⟩
  have hfae : f =ᵐ[volume.restrict (Icc (0:ℝ) 1)] (Icc (1 - e) 1).indicator (fun _ => (1:ℝ)) := by
    rw [hfdef]
    exact indicatorConstLp_coeFn
  have hTg : T g =ᵐ[volume.restrict (Icc (0:ℝ) 1)] F := by
    filter_upwards [hT g, ae_restrict_mem measurableSet_Icc] with x h1 h2
    exact h1.trans ((key g _ hg x h2).trans (hFdef x).symm)
  have hlow : F 1 / 2 * e ≤ inner ℝ f (T g) := by
    rw [hfdef, MeasureTheory.L2.inner_indicatorConstLp_one]
    have h4 : ∫ x in Icc (1 - e) 1, (T g) x ∂(volume.restrict (Icc (0:ℝ) 1))
        = ∫ x in Icc (1 - e) 1, F x ∂(volume.restrict (Icc (0:ℝ) 1)) :=
      integral_congr_ae (ae_restrict_of_ae hTg)
    have h5 : ∫ _ in Icc (1 - e) 1, F 1 / 2 ∂(volume.restrict (Icc (0:ℝ) 1))
        ≤ ∫ x in Icc (1 - e) 1, F x ∂(volume.restrict (Icc (0:ℝ) 1)) := by
      refine integral_mono_ae (integrable_const _) ?_ ?_
      · rw [Measure.restrict_restrict_of_subset hS]
        exact hF.integrableOn_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        refine (hδF ?_).le
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2]
    rw [setIntegral_const, hvol, smul_eq_mul] at h5
    rw [h4]
    linarith
  obtain ⟨u, hu, hun⟩ : ∃ u : Lp ℝ 2 (volume.restrict (Icc (0:ℝ) 1)),
      u =ᵐ[volume.restrict (Icc (0:ℝ) 1)] (Icc (1 - e) 1).indicator (fun _ => M * e) ∧
      ‖u‖ = M * e * Real.sqrt e :=
    ⟨indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Icc (1 - e) 1))
      (measure_ne_top _ _) (M * e), indicatorConstLp_coeFn, by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, hvol,
        Real.norm_of_nonneg (mul_nonneg hM0 he0.le), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]⟩
  have hup : ‖T f‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hT f, ae_restrict_mem measurableSet_Icc, hu] with x h1 h2 h3
    have e1 : (∫ s in (0:ℝ)..x, K (x - s) * (Icc (1 - e) 1).indicator (fun _ => (1:ℝ)) s)
        = ∫ s in Ioc 0 x ∩ Icc (1 - e) 1, K (x - s) := by
      rw [intervalIntegral.integral_of_le h2.1, ← setIntegral_indicator measurableSet_Icc]
      congr 1
      ext s
      simp only [indicator_apply]
      split_ifs <;> ring
    rw [h3, h1.trans (key f _ hfae x h2), e1]
    by_cases hx : x ∈ Icc (1 - e) 1
    · simp only [indicator_apply, if_pos hx]
      refine le_trans ?_ (Real.le_norm_self _)
      have hfin : volume (Ioc 0 x ∩ Icc (1 - e) 1) < ⊤ :=
        lt_of_le_of_lt (measure_mono inter_subset_right) measure_Icc_lt_top
      refine (norm_setIntegral_le_of_norm_le_const hfin (fun s _ => hKM _)).trans
        (mul_le_mul_of_nonneg_left ?_ hM0)
      refine (measureReal_mono inter_subset_right measure_Icc_lt_top.ne).trans_eq ?_
      simp only [Measure.real, Real.volume_Icc, sub_sub_cancel, ENNReal.toReal_ofReal he0.le]
    · have h0 : Ioc 0 x ∩ Icc (1 - e) 1 = ∅ := by
        ext s
        simp only [mem_empty_iff_false, iff_false]
        exact fun hs => hx ⟨hs.2.1.trans hs.1.2, h2.2⟩
      rw [h0, setIntegral_empty, norm_zero]
      exact norm_nonneg _
  rw [hun] at hup
  have hadj : ‖ContinuousLinearMap.adjoint T f‖ = ‖T f‖ := by
    have h : inner ℝ (ContinuousLinearMap.adjoint T f) (ContinuousLinearMap.adjoint T f)
        = inner ℝ (T f) (T f) := by
      have hc := DFunLike.congr_fun hN f
      change ContinuousLinearMap.adjoint T (T f) = T (ContinuousLinearMap.adjoint T f) at hc
      rw [ContinuousLinearMap.adjoint_inner_left, ← hc, ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have h6 : inner ℝ f (T g) ≤ ‖T f‖ * ‖g‖ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hadj]
    exact real_inner_le_norm _ _
  have h7 := h6.trans (mul_le_mul_of_nonneg_right hup (norm_nonneg g))
  have h8 := mul_lt_mul_of_pos_left hesm he0
  linarith
