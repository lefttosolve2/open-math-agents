import OMAStatements.S_mo_341476
import Mathlib

/-! Interpolate the convolution estimates on the boundary of the strip. -/

open MeasureTheory Set Filter Complex in
open scoped Topology ENNReal NNReal in
open scoped InnerProductSpace in
open scoped FourierTransform SchwartzMap in
open scoped Convolution in
open Complex.HadamardThreeLines in
open MeasureTheory Filter in
open scoped ENNReal NNReal Topology Convolution in
open Complex (continuous_re norm_cpow_eq_rpow_re_of_pos norm_exp norm_real Gamma slitPlane cpow_neg mul_im ofReal_mul sub_re sub_im ofReal_pow ofReal_ne_zero norm_I ofReal ofReal_zero ofReal_log) in
open Real (norm_of_nonneg rpow_add sqrt sq_sqrt norm_eq_abs exp_pos exp_le_exp zero_rpow rpow_natCast rpow_le_rpow rpow_mul pi_pos rpow_nonneg mul_rpow) in
open Filter (Eventually) in
open ContinuousLinearMap (mul_apply') in
open MeasureTheory (convolution_eq_swap) in
set_option maxHeartbeats 6000000 in
open scoped Real in
open Complex renaming mul_re → cMul_re, I → cI, ofReal_re → cOfReal_re in
open Eventually (of_forall) in
open ENNReal renaming ofReal → enOfReal in
open Module (finrank) in
open Measurable renaming aestronglyMeasurable → aeMeas in
open ContinuousLinearMap (mul) in
open Metric (ball) in
open OMA.S_mo_341476 in
theorem OMA.solution : type_of% @OMA.S_mo_341476.main := by
  let rightHalf : Set ℂ := {z | 0 < z.re}

  have isOpen_rightHalf : IsOpen rightHalf :=
    isOpen_lt continuous_const continuous_re

  have convex_rightHalf : Convex ℝ rightHalf := by
    intro x hx y hy a b ha hb hab
    change 0 < x.re at hx
    change 0 < y.re at hy
    change 0 < (a • x + b • y : ℂ).re
    rw [Complex.add_re, smul_re, smul_re, smul_eq_mul]
    by_cases h : a = 0
    · rw [h, zero_mul, zero_add]
      exact mul_pos (by linarith) hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hx)
        (mul_nonneg hb hy.le)

  have intg_laplace_power (s z : ℂ) (hs : -1 < s.re) (hz : 0 < z.re) :
      IntegrableOn (fun r : ℝ => (r : ℂ) ^ s * exp (-(z * r))) (Ioi 0) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs one_pos hz).mono'
    · unfold AEStronglyMeasurable
      exact ⟨_, by fun_prop, Filter.EventuallyEq.rfl⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [mem_Ioi] at hr
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hr, norm_exp]
      simp [cMul_re, mul_comm]

  have diff_laplace_power (s : ℂ) (hs : -1 < s.re) :
      DifferentiableOn ℂ (fun z : ℂ =>
        ∫ r : ℝ in Ioi 0, (r : ℂ) ^ s * exp (-(z * r))) rightHalf := by
    intro z hz
    change 0 < z.re at hz
    let U : Set ℂ := {w | z.re / 2 < w.re}
    let F : ℂ → ℝ → ℂ := fun w r => (r : ℂ) ^ s * exp (-(w * r))
    let D : ℂ → ℝ → ℂ := fun w r => F w r * (-(r : ℂ))
    let B : ℝ → ℝ := fun r => r ^ (s.re + 1) * exp (-(z.re / 2 * r))
    have hU : U ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by change z.re / 2 < z.re; linarith)
    have hB : Integrable B (volume.restrict (Ioi 0)) := by
      change IntegrableOn B (Ioi 0)
      have hs' : -1 < s.re + 1 := by linarith
      simpa [B] using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs' one_pos (half_pos hz)
    have hF (w : ℂ) : AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
      apply aeMeas
      unfold F
      fun_prop
    have hD : AEStronglyMeasurable (D z) (volume.restrict (Ioi 0)) := by
      apply aeMeas
      unfold D F
      fun_prop
    have hbound : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)), ∀ w ∈ U, ‖D w r‖ ≤ B r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr w hw
      change 0 < r at hr
      change z.re / 2 < w.re at hw
      unfold B D F
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hr,
        norm_exp, norm_neg, norm_real, norm_of_nonneg hr.le,
        rpow_add hr, rpow_one]
      rw [mul_right_comm]
      gcongr
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hw.le hr.le)
    have hdiff : ∀ᵐ r : ℝ ∂(volume.restrict (Ioi 0)),
        ∀ w ∈ U, HasDerivAt (F · r) (D w r) w := by
      filter_upwards [] with r w _
      have h := ((hasDerivAt_id w).mul_const (r : ℂ)).neg.cexp.const_mul ((r : ℂ) ^ s)
      simpa [D, F, mul_assoc] using h
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
      (of_forall hF) (intg_laplace_power s z hs hz) hD hbound hB
      hdiff).2.differentiableAt.differentiableWithinAt

  have laplace_power (s z : ℂ) (hs : -1 < s.re) (hz : 0 < z.re) :
      ∫ r : ℝ in Ioi 0, (r : ℂ) ^ s * exp (-(z * r)) =
        z ^ (-(s + 1)) * Gamma (s + 1) := by
    let F : ℂ → ℂ := fun w =>
      ∫ r : ℝ in Ioi 0, (r : ℂ) ^ s * exp (-(w * r))
    let G : ℂ → ℂ := fun w => w ^ (-(s + 1)) * Gamma (s + 1)
    have hF : AnalyticOnNhd ℂ F rightHalf :=
      (diff_laplace_power s hs).analyticOnNhd isOpen_rightHalf
    have hG : AnalyticOnNhd ℂ G rightHalf := by
      intro w hw
      change 0 < w.re at hw
      have hslit : w ∈ slitPlane := Or.inl hw
      exact (analyticAt_id.cpow analyticAt_const hslit).mul analyticAt_const
    have hreal (r : ℝ) (hr : 0 < r) : F r = G r := by
      have hsp : 0 < (s + 1).re := by simp; linarith
      have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hsp hr
      rw [one_div, Complex.inv_cpow_ofReal_nonneg hr.le, ← cpow_neg] at h
      simpa [F, G] using h
    have hclosure : (1 : ℂ) ∈ closure ({w | F w = G w} \ {1}) := by
      let _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      apply mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun r : ℝ => ((r + 1 : ℝ) : ℂ))
      · have hc : Continuous (fun r : ℝ => ((r + 1 : ℝ) : ℂ)) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      · filter_upwards [self_mem_nhdsWithin] with r hr
        change 0 < r at hr
        refine ⟨hreal _ (by linarith), ?_⟩
        simpa using (show r + 1 ≠ 1 by linarith)
    exact hF.eqOn_of_preconnected_of_mem_closure hG convex_rightHalf.isPreconnected
      (by change 0 < (1 : ℂ).re; simp) hclosure hz

  let E2 := EuclideanSpace ℝ (Fin 2)

  let E3 := E

  have slice (g : ℝ → ℂ) (t : ℝ) :
      (∫ y : E2, g (sqrt (t ^ 2 + ‖y‖ ^ 2))) =
        (2 * π : ℝ) • ∫ r in Ioi |t|, r • g r := by
    rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure E2) (fun r => g (sqrt (t ^ 2 + r ^ 2)))]
    have hdim : finrank ℝ E2 = 2 := by simp [E2]
    rw [hdim, measureReal_def, EuclideanSpace.volume_ball_fin_two]
    norm_num only [one_pow, pow_one, mul_one, ENNReal.toReal_ofReal pi_nonneg, two_nsmul]
    have hd : (fun x : ℝ => sqrt (t ^ 2 + x ^ 2)) '' Ioi 0 = Ioi |t| := by
      ext u
      constructor
      · rintro ⟨x, hx, rfl⟩
        change 0 < x at hx
        change |t| < sqrt (t ^ 2 + x ^ 2)
        rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
        nlinarith
      · intro hu
        change |t| < u at hu
        have hu0 : 0 < u := (abs_nonneg t).trans_lt hu
        have hpos : 0 < u ^ 2 - t ^ 2 := by
          rw [sub_pos, ← sq_abs t]
          gcongr
        refine ⟨sqrt (u ^ 2 - t ^ 2), sqrt_pos.2 hpos, ?_⟩
        change sqrt (t ^ 2 + sqrt (u ^ 2 - t ^ 2) ^ 2) = u
        rw [sq_sqrt hpos.le]
        ring_nf
        exact sqrt_sq hu0.le
    have hchange := integral_image_eq_integral_abs_deriv_smul
      (s := Ioi (0 : ℝ))
      (f := fun x => sqrt (t ^ 2 + x ^ 2))
      (f' := fun x => x / sqrt (t ^ 2 + x ^ 2))
      measurableSet_Ioi
      (by
        intro x hx
        change 0 < x at hx
        have hp : 0 < t ^ 2 + x ^ 2 := by positivity
        apply HasDerivAt.hasDerivWithinAt
        have he := (((hasDerivAt_id x).pow 2).const_add (t ^ 2)).sqrt hp.ne'
        have hmul : (2 : ℝ) * x * 1 / (2 * sqrt (t ^ 2 + x ^ 2)) =
            x / sqrt (t ^ 2 + x ^ 2) := by
          rw [mul_one, mul_comm (2 : ℝ) x, mul_div_assoc, div_mul_cancel_left₀ (by norm_num),
            div_eq_mul_inv]
        have he' : HasDerivAt (fun y : ℝ => sqrt (t ^ 2 + y ^ 2))
            (2 * x * 1 / (2 * sqrt (t ^ 2 + x ^ 2))) x := by
          norm_num [id] at he ⊢
          exact he
        rwa [hmul] at he')
      (by
        intro a ha b hb he
        change 0 < a at ha
        change 0 < b at hb
        have h := congrArg (fun q : ℝ => q ^ 2) he
        simp only [sq_sqrt (by positivity : 0 ≤ t ^ 2 + a ^ 2),
          sq_sqrt (by positivity : 0 ≤ t ^ 2 + b ^ 2)] at h
        nlinarith) (fun r => r • g r)
    rw [hd] at hchange
    have hchange' : (∫ r in Ioi |t|, r • g r) =
        ∫ x in Ioi (0 : ℝ), x • g (sqrt (t ^ 2 + x ^ 2)) := by
      rw [hchange]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hp : 0 < sqrt (t ^ 2 + x ^ 2) := sqrt_pos.2 (by
        change 0 < x at hx
        positivity)
      dsimp only
      rw [abs_of_nonneg (div_nonneg hx.le hp.le), smul_smul, div_mul_cancel₀ _ hp.ne']
    rw [hchange']
    rw [two_mul, add_smul]
    simp [pi_nonneg]

  have slice_swap (g : ℝ → ℂ) (hg : Measurable g)
      (hi : IntegrableOn (fun r : ℝ => (r ^ 2 : ℝ) • g r) (Ioi 0))
      (s : ℝ) :
      (∫ t : ℝ, exp (-cI * s * t) *
          (∫ r in Ioi |t|, (r : ℂ) * g r)) =
        ∫ r in Ioi (0 : ℝ), (r : ℂ) * g r *
          (∫ t in Ioo (-r) r, exp (-cI * s * t)) := by
    let ν : Measure ℝ := volume.restrict (Ioi 0)
    let F : ℝ × ℝ → ℂ := fun p =>
      if |p.1| < p.2 then exp (-cI * s * p.1) * (p.2 : ℂ) * g p.2 else 0
    have hF : Measurable F := by
      apply Measurable.ite
      · exact measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_snd
      · fun_prop
      · exact measurable_const
    have hnorm (r : ℝ) (hr : 0 < r) :
        (fun t => ‖F (t, r)‖) = (Ioo (-r) r).indicator (fun _ => r * ‖g r‖) := by
      funext t
      have hcond : |t| < r ↔ t ∈ Ioo (-r) r := abs_lt
      by_cases h : |t| < r
      · simp [F, h, hcond.mp h, norm_exp, cMul_re,
          mul_im, norm_real, abs_of_pos hr]
      · simp [F, h, (not_congr hcond).mp h]
    have hFint : Integrable F (volume.prod ν) := by
      rw [integrable_prod_iff' hF.aestronglyMeasurable]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hmeas : Measurable (fun t : ℝ => F (t, r)) :=
          hF.comp (measurable_id.prodMk measurable_const)
        apply (integrable_norm_iff hmeas.aestronglyMeasurable).mp
        rw [hnorm r hr]
        exact (integrable_indicator_iff measurableSet_Ioo).2
          (integrableOn_const (by simp [volume_Ioo]))
      · apply hi.norm.const_mul 2 |>.congr
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [hnorm r hr, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
        simp only [volume_real_Ioo, sub_neg_eq_add]
        rw [max_eq_left (by linarith [show 0 < r from hr])]
        rw [norm_smul, norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        ring
    calc
      _ = ∫ t : ℝ, (∫ r : ℝ, F (t,r) ∂ν) := by
        apply integral_congr_ae
        filter_upwards [] with t
        unfold ν
        rw [← integral_const_mul]
        have hincl : Ioi |t| ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (abs_nonneg t)
        conv_lhs => rw [← Measure.restrict_restrict_of_subset (μ := volume) hincl,
          ← integral_indicator measurableSet_Ioi]
        apply integral_congr_ae
        filter_upwards [] with r
        by_cases h : |t| < r <;> simp [F, h, Set.indicator_of_mem, mul_assoc]
      _ = ∫ r : ℝ, (∫ t : ℝ, F (t,r)) ∂ν := integral_integral_swap hFint
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r _
        dsimp only
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
        apply integral_congr_ae
        filter_upwards [] with t
        have hcond : |t| < r ↔ t ∈ Ioo (-r) r := abs_lt
        by_cases h : |t| < r
        · simp [F, h, hcond.mp h, mul_comm, mul_left_comm, mul_assoc]
        · simp [F, h, (not_congr hcond).mp h]

  have exists_isometry {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      [FiniteDimensional ℝ U] (a b : U) (h : ‖a‖ = ‖b‖) :
      ∃ e : U ≃ₗᵢ[ℝ] U, e a = b := by
    by_cases hab : a + b = 0
    · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
      simpa using (eq_neg_of_add_eq_zero_right hab).symm
    · refine ⟨(ℝ ∙ (a + b)).reflection, ?_⟩
      have hden : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hab)
      have hn : ‖a + b‖ ^ 2 = (2 : ℝ) * ⟪a + b, a⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, h]
        rw [real_inner_comm a b]
        ring
      rw [Submodule.reflection_singleton_apply]
      simp only [RCLike.ofReal_real_eq_id, id_eq, two_nsmul, ← add_smul]
      rw [← two_mul, ← mul_div_assoc, ← hn, div_self hden, one_smul, add_sub_cancel_left]

  let Cylinder := WithLp 2 (ℝ × E2)

  let cylinderEquivalent : E3 ≃ₗᵢ[ℝ] Cylinder := by
    have hdim : finrank ℝ Cylinder = 3 := by
      rw [(WithLp.linearEquiv 2 ℝ (ℝ × E2)).finrank_eq, Module.finrank_prod]
      simp [E2]
    let b := (stdOrthonormalBasis ℝ Cylinder).reindex (finCongr hdim)
    exact b.repr.symm

  have cylindrical_coords (ξ : E3) :
      ∃ e : Cylinder ≃ₗᵢ[ℝ] E3, ∀ p : Cylinder, ⟪ξ, e p⟫_ℝ = ‖ξ‖ * p.fst := by
    let b : Cylinder := WithLp.toLp 2 (‖ξ‖, (0 : E2))
    have hb : ‖b‖ = ‖ξ‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [b]
    obtain ⟨o, ho⟩ := exists_isometry (cylinderEquivalent ξ) b (by simpa using hb.symm)
    let T := cylinderEquivalent.trans o
    have hT : T ξ = b := ho
    refine ⟨T.symm, fun p => ?_⟩
    rw [← T.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hT,
      WithLp.prod_inner_apply]
    simp [b, mul_comm]

  have integral_cylinder (g : ℝ → ℂ) (hg : Measurable g)
      (h : Integrable (fun x : E3 => g ‖x‖)) (ξ : E3) (a : ℝ) :
      (∫ x : E3, exp (-cI * a * ⟪ξ, x⟫_ℝ) * g ‖x‖) =
        (2 * π : ℝ) • ∫ t : ℝ, exp (-cI * (a * ‖ξ‖) * t) *
           (∫ r in Ioi |t|, (r : ℂ) * g r) := by
    obtain ⟨e, he⟩ := cylindrical_coords ξ
    rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding]
    simp only [he, LinearIsometryEquiv.norm_map]
    let q : (ℝ × E2) ≃ᵐ Cylinder := MeasurableEquiv.toLp 2 _
    have hq : MeasurePreserving q := (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ E2).symm
    rw [← hq.integral_comp q.measurableEmbedding]
    have hnorm (p : ℝ × E2) : ‖q p‖ = sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) := by
      rw [← sqrt_sq (norm_nonneg (q p)), WithLp.prod_norm_sq_eq_of_L2]
      have hp : ‖p.1‖ ^ 2 = p.1 ^ 2 := by rw [norm_eq_abs, sq_abs]
      simpa [q] using congrArg (fun x : ℝ => sqrt (x + ‖p.2‖ ^ 2)) hp
    have hprod : Integrable (fun p : ℝ × E2 =>
        exp (-cI * (a * ‖ξ‖) * p.1) *
        g (sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2))) := by
      have hg0 : Integrable (fun p : ℝ × E2 => g ‖e (q p)‖) := by
        exact hq.integrable_comp_of_integrable (e.measurePreserving.integrable_comp_of_integrable h)
      apply hg0.mono
      · exact (by fun_prop : Measurable (fun p : ℝ × E2 =>
          exp (-cI * (a * ‖ξ‖) * p.1) *
            g (sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)))).aestronglyMeasurable
      · filter_upwards [] with p
        rw [LinearIsometryEquiv.norm_map, hnorm, norm_mul, norm_exp]
        simp [cMul_re, mul_im]
    have hL :
        (∫ p : ℝ × E2, exp (-I * a * ↑(‖ξ‖ * (q p).fst)) * g ‖q p‖) =
        ∫ p : ℝ × E2, exp (-I * ↑(a * ‖ξ‖) * p.1) *
          g (sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [hnorm]
      simp [q, mul_assoc, mul_left_comm, mul_comm]
    rw [hL]
    change (∫ p : ℝ × E2, exp (-I * ↑(a * ‖ξ‖) * p.1) *
          g (sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2)) ∂((volume : Measure ℝ).prod volume)) = _
    simp only [ofReal_mul]
    rw [integral_prod _ (show Integrable _ ((volume : Measure ℝ).prod volume) from hprod)]
    simp_rw [integral_const_mul, slice, real_smul, ← mul_assoc]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    push_cast
    simp_rw [mul_assoc]
    ring

  have angular_scale (s r : ℝ) (hr : 0 < r) :
      (∫ t in Ioo (-r) r, exp (-I * s * t)) =
        r • ∫ u in Ioo (-1 : ℝ) 1, exp (-I * s * u * r) := by
    simp only [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
      (show -r ≤ r by linarith), ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    have h := intervalIntegral.smul_integral_comp_mul_right
      (fun t : ℝ => exp (-I * s * t)) r (a := -1) (b := 1)
    simpa [mul_assoc] using h.symm

  have radial_spherical (g : ℝ → ℂ) (hg : Measurable g)
      (hi : IntegrableOn (fun r : ℝ => (r ^ 2 : ℝ) • g r) (Ioi 0))
      (h : Integrable (fun x : E3 => g ‖x‖)) (ξ : E3) (a : ℝ) :
      (∫ x : E3, exp (-cI * a * ⟪ξ, x⟫_ℝ) * g ‖x‖) =
        (2 * π : ℝ) • ∫ u in Ioo (-1 : ℝ) 1, ∫ r in Ioi (0 : ℝ),
          (r ^ 2 : ℝ) • g r * exp (-I * (a * ‖ξ‖) * u * r) := by
    rw [integral_cylinder g hg h ξ a]
    simp only [← ofReal_mul]
    rw [slice_swap g hg hi (a * ‖ξ‖)]
    congr 1
    set s := a * ‖ξ‖
    let F : ℝ × ℝ → ℂ := fun p =>
      (p.1 ^ 2 : ℝ) • g p.1 * exp (-I * s * p.2 * p.1)
    have hF : Measurable F := by unfold F; fun_prop
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    let ν : Measure ℝ := volume.restrict (Ioo (-1) 1)
    have hn (r u : ℝ) : ‖F (r,u)‖ = ‖(r ^ 2 : ℝ) • g r‖ := by
      simp [F, norm_exp, cMul_re, mul_im]
    have hFi : Integrable F (μ.prod ν) := by
      rw [integrable_prod_iff hF.aestronglyMeasurable]
      constructor
      · filter_upwards [] with r
        have hm : Measurable (fun u : ℝ => F (r,u)) :=
          hF.comp (measurable_const.prodMk measurable_id)
        apply (integrable_norm_iff hm.aestronglyMeasurable).mp
        simpa only [hn] using
          (integrable_const (μ := ν) ‖(r ^ 2 : ℝ) • g r‖)
      · simpa only [hn, integral_const, smul_eq_mul] using hi.norm.const_mul (ν.real univ)
    calc
      _ = ∫ r : ℝ, (∫ u : ℝ, F (r,u) ∂ν) ∂μ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [angular_scale s r hr, real_smul, ← mul_assoc, ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u _
        simp [F, real_smul, pow_two, ofReal_mul, mul_assoc, mul_left_comm, mul_comm]
      _ = ∫ u : ℝ, (∫ r : ℝ, F (r,u) ∂μ) ∂ν := integral_integral_swap hFi
      _ = _ := rfl

  let phaseDen (ε s u : ℝ) : ℂ :=
    (ε : ℂ) - I * (1 - (s : ℂ) * u)

  let dampingFamily (ε : ℝ) (z : ℂ) (r : ℝ) : ℂ :=
    (2 - z) * exp ((I - (ε : ℂ)) * r) * (r : ℂ) ^ (-z)

  have meas_dampingFamily (ε : ℝ) (z : ℂ) :
      Measurable (dampingFamily ε z) := by unfold dampingFamily; fun_prop

  have re_phaseDen (ε s u : ℝ) : (phaseDen ε s u).re = ε := by
    simp [phaseDen, sub_re, cMul_re, sub_im, mul_im]

  have dampingFamily_power (ε : ℝ) (z : ℂ) (s u r : ℝ) (hr : 0 < r) :
      (r ^ 2 : ℝ) • dampingFamily ε z r * exp (-I * s * u * r) =
        (2 - z) * ((r : ℂ) ^ ((2 : ℂ) - z) * exp (-(phaseDen ε s u * r))) := by
    unfold dampingFamily
    rw [real_smul, ofReal_pow, sub_eq_add_neg (2 : ℂ), cpow_add _ _
      (ofReal_ne_zero.mpr hr.ne'), cpow_two]
    have he : exp (-(phaseDen ε s u * r)) =
        exp ((I - (ε : ℂ)) * r) * exp (-I * s * u * r) := by
      rw [← exp_add]
      congr 1
      unfold phaseDen
      ring
    rw [he]
    ring

  have intg_rsq_dampingFamily (ε : ℝ) (z : ℂ) (hε : 0 < ε) (hz : z.re < 3) :
      IntegrableOn (fun r : ℝ => (r ^ 2 : ℝ) • dampingFamily ε z r) (Ioi 0) := by
    have hs : -1 < ((2 : ℂ) - z).re := by simp; linarith
    have hi := (intg_laplace_power (2 - z) (phaseDen ε 0 0) hs
      (by rwa [re_phaseDen])).const_mul (2 - z)
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp := dampingFamily_power ε z 0 0 r hr
    simpa using hp.symm

  have intg_dampingFamily (ε : ℝ) (z : ℂ) (hε : 0 < ε) (hz : z.re < 3) :
      Integrable (fun x : E3 => dampingFamily ε z ‖x‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3)
      (f := dampingFamily ε z)]
    have hdim : finrank ℝ E3 = 3 := by simp [E3, E]
    simpa [hdim] using intg_rsq_dampingFamily ε z hε hz

  have dampingFourier (ε : ℝ) (z : ℂ) (hε : 0 < ε) (hz : z.re < 3) (ξ : E3) (a : ℝ) :
      (∫ x : E3, exp (-cI * a * ⟪ξ, x⟫_ℝ) * dampingFamily ε z ‖x‖) =
        (2 * π : ℝ) •
          ((2 - z) * Gamma (3 - z) *
            (∫ u in Ioo (-1 : ℝ) 1, phaseDen ε (a * ‖ξ‖) u ^ (z - 3))) := by
    rw [radial_spherical _ (meas_dampingFamily ε z) (intg_rsq_dampingFamily ε z hε hz)
      (intg_dampingFamily ε z hε hz)]
    congr 1
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    dsimp only
    calc
      _ = (2 - z) * (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (2 - z) *
            exp (-(phaseDen ε (a * ‖ξ‖) u * r))) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        simpa only [ofReal_mul] using dampingFamily_power ε z (a * ‖ξ‖) u r hr
      _ = _ := by
        rw [laplace_power _ _ (by simp; linarith) (by rwa [re_phaseDen])]
        have he : (2 : ℂ) - z + 1 = 3 - z := by ring
        rw [he, neg_sub]; ring

  have phaseDen_slit (ε s u : ℝ) (hε : 0 < ε) : phaseDen ε s u ∈ slitPlane :=
    Or.inl (by rwa [re_phaseDen])

  have cont_phasePow (ε s : ℝ) (z : ℂ) (hε : 0 < ε) :
      Continuous (fun u : ℝ => phaseDen ε s u ^ z) := by
    apply continuous_iff_continuousAt.2
    intro u
    have h : Continuous (phaseDen ε s) := by unfold phaseDen; fun_prop
    exact h.continuousAt.cpow continuousAt_const (phaseDen_slit ε s u hε)

  have phase_deriv (ε s : ℝ) (z : ℂ) (hε : 0 < ε) (u : ℝ) :
      HasDerivAt (fun v : ℝ => phaseDen ε s v ^ z)
        (z * phaseDen ε s u ^ (z - 1) * (I * s)) u := by
    have hd := (hasDerivAt_id (u : ℂ)).const_mul (s : ℂ)
    have he := ((hd.const_sub 1).const_mul I).const_sub (ε : ℂ)
    have hv : HasDerivAt (fun v : ℂ => (ε : ℂ) - I * (1 - (s : ℂ) * v)) (I * (s : ℂ))
        (u : ℂ) := by
      simpa using he
    exact (hv.cpow_const (phaseDen_slit ε s u hε)).comp_ofReal

  have norm_phasePow (ε s u : ℝ) (z : ℂ) (hε : 0 < ε) :
      ‖phaseDen ε s u ^ z‖ ≤ ‖phaseDen ε s u‖ ^ z.re * exp (π * |z.im|) := by
    have hn : phaseDen ε s u ≠ 0 := Complex.slitPlane_ne_zero (phaseDen_slit ε s u hε)
    rw [Complex.norm_cpow_of_ne_zero hn z, div_eq_mul_inv, ← Real.exp_neg]
    gcongr
    calc
      -((phaseDen ε s u).arg * z.im) ≤ |(phaseDen ε s u).arg * z.im| := neg_le_abs _
      _ = |(phaseDen ε s u).arg| * |z.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)

  have norm_gamma (t : ℝ) :
      ‖Gamma (1 - I * (t : ℂ))‖ ≤ 1 := by
    rw [Complex.Gamma_eq_integral (by simp [cMul_re] : 0 < (1 - I * (t : ℂ)).re)]
    apply (norm_integral_le_integral_norm _).trans
    have hnorm : (∫ r in Ioi (0 : ℝ), ‖(r : ℂ) ^ (1 - I * (t : ℂ) - 1) *
        exp (-(r : ℂ))‖) = ∫ r in Ioi (0 : ℝ), exp (-r) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hr, norm_exp]
      simp [cMul_re]
    simp_rw [ofReal_exp, Complex.ofReal_neg,
      mul_comm (exp _)]
    rw [hnorm]
    simpa using (le_of_eq (integral_exp_neg_Ioi 0))

  have phase_mean_bound (ε s t : ℝ) (hε : 0 < ε) (hs : 0 ≤ s) :
      ‖(-(I * (t : ℂ))) *
        (∫ u in Ioo (-1 : ℝ) 1, phaseDen ε s u ^ (I * (t : ℂ) - 1))‖ ≤
          4 * (1 + |t|) * exp (π * |t|) := by
    by_cases hsmall : s ≤ 1 / 2
    · rw [norm_mul, norm_neg, norm_mul, norm_I, one_mul, norm_real,
        norm_eq_abs]
      have hp (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) : (1 / 2 : ℝ) ≤ ‖phaseDen ε s u‖ := by
        have him : (phaseDen ε s u).im = -(1 - s * u) := by
          simp [phaseDen, sub_re, cMul_re, sub_im, mul_im]
        apply le_trans _ (Complex.abs_im_le_norm _)
        rw [him, abs_neg]
        have hu' := hu.2
        have huv : s * u ≤ s := by simpa using mul_le_mul_of_nonneg_left hu'.le hs
        linarith [le_abs_self (1 - s * u)]
      have hn (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
          ‖phaseDen ε s u ^ (I * (t : ℂ) - 1)‖ ≤ 2 * exp (π * |t|) := by
        apply (norm_phasePow ε s u _ hε).trans
        simp only [sub_re, sub_im, cMul_re, mul_im,
          Complex.I_re, Complex.I_im, cOfReal_re, Complex.ofReal_im, one_re,
          one_im, zero_mul, one_mul, mul_zero, sub_zero, zero_sub, zero_add]
        rw [rpow_neg_one]
        gcongr
        simpa using (inv_le_inv₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hp u hu))
          (by norm_num : (0 : ℝ) < 1 / 2)).2 (hp u hu)
      have hm : ‖∫ u in Ioo (-1 : ℝ) 1, phaseDen ε s u ^ (I * (t : ℂ) - 1)‖ ≤
          4 * exp (π * |t|) := by
        apply (norm_integral_le_integral_norm _).trans
        calc
          _ ≤ ∫ u in Ioo (-1 : ℝ) 1, 2 * exp (π * |t|) := by
            apply setIntegral_mono_on
            · exact ((cont_phasePow ε s _ hε).norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                Ioo_subset_Icc_self
            · exact integrableOn_const (by simp [volume_Ioo])
            · exact measurableSet_Ioo
            · exact hn
          _ = _ := by norm_num [setIntegral_const, volume_real_Ioo, smul_eq_mul, mul_assoc] <;> ring
      calc
        _ ≤ |t| * (4 * exp (π * |t|)) := mul_le_mul_of_nonneg_left hm (abs_nonneg t)
        _ ≤ _ := by nlinarith [exp_pos (π * |t|)]
    · have hs' : 0 < s := by linarith
      let p : ℂ := I * (t : ℂ)
      let V := ∫ u in Ioo (-1 : ℝ) 1, phaseDen ε s u ^ (p - 1)
      have hFTC : p * (I * (s : ℂ)) * V =
          phaseDen ε s 1 ^ p - phaseDen ε s (-1) ^ p := by
        unfold V
        rw [← integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => phaseDen ε s u ^ p)
        · intro u _
          convert phase_deriv ε s p hε u using 1 <;> first | rfl | ring
        · exact (continuous_const.mul (cont_phasePow ε s (p - 1) hε)).intervalIntegrable ..
      have ha (u : ℝ) : ‖phaseDen ε s u ^ p‖ ≤ exp (π * |t|) := by
        simpa [p, cMul_re, mul_im] using norm_phasePow ε s u p hε
      have hd : ‖p * (I * (s : ℂ)) * V‖ ≤ 2 * exp (π * |t|) := by
        rw [hFTC]
        exact (norm_sub_le _ _).trans (by linarith [ha 1, ha (-1)])
      simp only [norm_mul, norm_I, norm_real, norm_eq_abs,
        abs_of_pos hs', one_mul] at hd
      change ‖-p * V‖ ≤ _
      rw [norm_mul, norm_neg]
      have he : ‖p‖ * ‖V‖ ≤ 4 * exp (π * |t|) := by
        have hm : 0 ≤ ‖p‖ * ‖V‖ := by positivity
        dsimp only [p] at hd hm ⊢
        simp only [norm_mul, norm_I, norm_real, norm_eq_abs, one_mul] at hd hm ⊢
        nlinarith [mul_nonneg (show 0 ≤ s - 1/2 by linarith) hm]
      exact he.trans (by nlinarith [exp_pos (π * |t|), abs_nonneg t])

  have damping_fourier_endpoint (ε : ℝ) (z : ℂ) (hε : 0 < ε) (hz : z.re = 2) (ξ : E3) :
      ‖𝓕 (fun x : E3 => dampingFamily ε z ‖x‖) ξ‖ ≤
        (8 * π) * (1 + |z.im|) * exp (π * |z.im|) := by
    have ha : z = (2 : ℂ) + I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hz, cMul_re, mul_im]
    rw [Real.fourier_eq']
    have he : (∫ v : E3, exp ((↑(-2 * π * ⟪v, ξ⟫_ℝ) * I)) •
          dampingFamily ε z ‖v‖) =
        ∫ v : E3, exp (-I * ↑(2 * π) * ⟪ξ, v⟫_ℝ) * dampingFamily ε z ‖v‖ := by
      apply integral_congr_ae
      filter_upwards [] with v
      rw [smul_eq_mul, real_inner_comm v ξ]
      push_cast
      ring_nf
    rw [he, dampingFourier _ _ hε (by linarith) _ _]
    let t := z.im
    rw [show (2 : ℂ) - z = -(I * (t : ℂ)) by rw [ha]; ring,
      show (3 : ℂ) - z = 1 - I * (t : ℂ) by rw [ha]; ring,
      show z - (3 : ℂ) = I * (t : ℂ) - 1 by rw [ha]; ring]
    rw [norm_smul, norm_of_nonneg (by positivity), mul_right_comm (-(I * (t : ℂ))),
      norm_mul]
    have hφ := phase_mean_bound ε (2 * π * ‖ξ‖) t hε (by positivity)
    have hγ := norm_gamma t
    calc
      _ ≤ (2 * π) * ((4 * (1 + |t|) * exp (π * |t|)) * 1) := by gcongr
      _ = _ := by dsimp only [t]; ring

  have ae_fourier_L2 (f : E3 → ℂ) (hi : Integrable f) (h2 : MemLp f 2 volume) :
      ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) =ᵐ[volume] 𝓕 f := by
    let A : Lp ℂ 2 (volume : Measure E3) := 𝓕 (h2.toLp f)
    have hA : LocallyIntegrable (A : E3 → ℂ) volume := (Lp.memLp A).locallyIntegrable (by norm_num)
    have hF : LocallyIntegrable (𝓕 f) volume := (VectorFourier.fourierIntegral_continuous continuous_fourierChar
      (innerSL ℝ).continuous₂ hi).locallyIntegrable
    refine ae_eq_of_integral_contDiff_smul_eq hA hF ?_
    intro g hg hs
    have hg' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => ((g x : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hg
    let G : 𝓢(E3, ℂ) := (hs.comp_left (g := ofReal) (by simp)).toSchwartzMap hg'
    have he := congrArg (fun T : 𝓢'(E3, ℂ) => T G)
      (MeasureTheory.Lp.fourier_toTemperedDistribution_eq (h2.toLp f))
    change (𝓕 (((h2.toLp f) : Lp ℂ 2 (volume : Measure E3)) : 𝓢'(E3, ℂ))) G =
      (((A : Lp ℂ 2 (volume : Measure E3)) : 𝓢'(E3, ℂ)) G) at he
    rw [TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply (μ := (volume : Measure E3)),
      Lp.toTemperedDistribution_apply (μ := (volume : Measure E3))] at he
    calc
      _ = ∫ x, G x • A x := by rfl
      _ = ∫ x, (𝓕 G) x • (h2.toLp f) x := he.symm
      _ = ∫ x, (𝓕 G) x • f x := by
        apply integral_congr_ae
        filter_upwards [h2.coeFn_toLp] with x hx
        rw [hx]
      _ = _ := by
        have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip
          continuous_fourierChar (L := innerₗ E3) continuous_inner hi (G.integrable (μ := (volume : Measure E3)))
        have hf : (innerₗ E3 : E3 →ₗ[ℝ] E3 →ₗ[ℝ] ℝ).flip = innerₗ E3 := by
          apply LinearMap.ext
          intro a
          apply LinearMap.ext
          intro b
          change ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ
          exact real_inner_comm _ _
        rw [hf] at hh
        change (∫ x, (𝓕 f) x • G x) = ∫ x, f x • (𝓕 (G : E3 → ℂ)) x at hh
        simpa [G, SchwartzMap.fourier_coe, real_smul, smul_eq_mul, mul_comm] using hh.symm

  let conv (K f : E3 → ℂ) : E3 → ℂ :=
    K ⋆[mul ℂ ℂ, volume] f

  have pointwise_conv_le (K f : E3 → ℂ) (x : E3) (B : ℝ) (hB : 0 ≤ B)
      (hK : Integrable K) (hf : ∀ y, ‖f y‖ ≤ B) :
      ‖conv K f x‖ ≤ B * (∫ y, ‖K y‖) := by
    rw [conv, MeasureTheory.convolution_def]
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
      (hK.norm.const_mul B)
    filter_upwards [] with y
    simp only [mul_apply', norm_mul]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)

  have memLp_two (f : E3 → ℂ) (hf : Integrable f)
      (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) : MemLp f 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hf.1).2
    refine (hf.norm.const_mul B).mono' ?_ ?_
    · exact hf.1.norm.pow 2
    · filter_upwards [] with x
      rw [norm_of_nonneg (sq_nonneg _), pow_two, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

  have l2_conv_le (K f : E3 → ℂ) (hK : Integrable K) (hf : Integrable f)
      (hf2 : MemLp f 2 volume) (B : ℝ) (hB : 0 ≤ B) (hbf : ∀ x, ‖f x‖ ≤ B)
      (M : ℝ≥0) (hM : ∀ ξ, ‖𝓕 K ξ‖ ≤ M) :
      eLpNorm (conv K f) 2 volume ≤ (M : ℝ≥0∞) * eLpNorm f 2 volume := by
    have hi : Integrable (conv K f) := hK.integrable_convolution _ hf
    have hi2 : MemLp (conv K f) 2 volume :=
      memLp_two _ hi _ (fun x => pointwise_conv_le K f x B hB hK hbf)
    let F : Lp ℂ 2 (volume : Measure E3) := hf2.toLp f
    let T : Lp ℂ 2 (volume : Measure E3) := hi2.toLp (conv K f)
    have hFa := ae_fourier_L2 f hf hf2
    have hTa := ae_fourier_L2 (conv K f) hi hi2
    have hab :
        ∀ᵐ ξ ∂volume, ‖((𝓕 T : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) ξ‖ ≤
          (M : ℝ) * ‖((𝓕 F : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) ξ‖ := by
      filter_upwards [hFa, hTa] with ξ hx hy
      change ((𝓕 F : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) ξ = 𝓕 f ξ at hx
      change ((𝓕 T : Lp ℂ 2 (volume : Measure E3)) : E3 → ℂ) ξ = 𝓕 (conv K f) ξ at hy
      rw [hx, hy, Real.fourier_mul_convolution_eq hK hf, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)
    have hb := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hab 2
    rw [← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm,
      Lp.norm_fourier_eq, Lp.norm_fourier_eq, ofReal_norm, ofReal_norm,
      ENNReal.smul_def, smul_eq_mul] at hb
    rwa [Lp.enorm_toLp hi2, Lp.enorm_toLp hf2] at hb

  have exponential_integral_diff {X : Type} [MeasurableSpace X]
      (μ : Measure X) (b : X → ℂ) (c : X → ℝ) (hb : Measurable b) (hc : Measurable c)
      {l u : ℝ}
      (hl : Integrable (fun x => b x * exp (c x * (l : ℂ))) μ)
      (hu : Integrable (fun x => b x * exp (c x * (u : ℂ))) μ) :
      DifferentiableOn ℂ (fun z : ℂ => ∫ x, b x * exp (c x * z) ∂μ)
        {z : ℂ | l < z.re ∧ z.re < u} := by
    intro z hz
    obtain ⟨hzl, hzu⟩ : l < z.re ∧ z.re < u := hz
    let d := min (z.re - l) (u - z.re) / 2
    have hd : 0 < d := half_pos (lt_min (sub_pos.mpr hzl) (sub_pos.mpr hzu))
    let F := fun (w : ℂ) (x : X) => b x * exp (c x * w)
    let D := fun (w : ℂ) (x : X) => F w x * (c x : ℂ)
    let A := fun x => ‖F l x‖ + ‖F u x‖
    have hA : Integrable A μ := hl.norm.add hu.norm
    have hF (w : ℂ) : Measurable (F w) := by unfold F; fun_prop
    have hD (w : ℂ) : Measurable (D w) := by unfold D; fun_prop
    have hN (w : ℂ) (x : X) : ‖F w x‖ = ‖b x‖ * exp (w.re * c x) := by
      simp [F, norm_exp, cMul_re, mul_comm]
    have hmax (w : ℂ) (hw : w ∈ ball z d) :
        ∀ x : X, exp (w.re * c x + d * |c x|) ≤
          exp (l * c x) + exp (u * c x) := by
      have hw' : |(w - z).re| < d :=
        (Complex.abs_re_le_norm _).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
      simp only [sub_re, abs_lt] at hw'
      have hd1 : d + d ≤ z.re - l :=
        by dsimp only [d]; linarith [min_le_left (z.re - l) (u - z.re)]
      have hd2 : d + d ≤ u - z.re :=
        by dsimp only [d]; linarith [min_le_right (z.re - l) (u - z.re)]
      intro x
      by_cases h : 0 ≤ c x
      · rw [abs_of_nonneg h, ← add_mul]
        exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) h)).trans
          (le_add_of_nonneg_left (exp_nonneg _))
      · have h' : c x ≤ 0 := le_of_not_ge h
        rw [abs_of_nonpos h', mul_neg, ← sub_eq_add_neg, ← sub_mul]
        exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith) h')).trans
          (le_add_of_nonneg_right (exp_nonneg _))
    have hbound (w : ℂ) (hw : w ∈ ball z d) (x : X) : ‖D w x‖ ≤ d⁻¹ * A x := by
      dsimp only [D]
      rw [norm_mul, hN, norm_real, norm_eq_abs]
      have hc0 : |c x| ≤ d⁻¹ * exp (d * |c x|) := by
        rw [inv_mul_eq_div, le_div_iff₀ hd]
        linarith [add_one_le_exp (d * |c x|)]
      calc
        _ ≤ ‖b x‖ * exp (w.re * c x) * (d⁻¹ * exp (d * |c x|)) := by gcongr
        _ = (d⁻¹ * ‖b x‖) * exp (w.re * c x + d * |c x|) := by rw [exp_add]; ring
        _ ≤ d⁻¹ * A x := by
          dsimp only [A]
          rw [hN, hN]
          simp only [cOfReal_re]
          rw [← mul_add, ← mul_assoc]
          gcongr
          exact hmax w hw x
    have hz_int : Integrable (F z) μ := by
      refine hA.mono' (hF z).aestronglyMeasurable ?_
      filter_upwards [] with x
      dsimp only [A]
      rw [hN, hN, hN, cOfReal_re, cOfReal_re, ← mul_add]
      gcongr
      exact (exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg hd.le (abs_nonneg _)))).trans
        (hmax z (Metric.mem_ball_self hd) x)
    have hdiff (w : ℂ) (x : X) : HasDerivAt (F · x) (D w x) w := by
      simpa [D, F, mul_assoc] using
        ((((hasDerivAt_id w).const_mul (c x : ℂ)).cexp).const_mul (b x))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hd)
      (of_forall fun w => (hF w).aestronglyMeasurable)
      hz_int (hD z).aestronglyMeasurable
      (of_forall fun x w hw => hbound w hw x) (hA.const_mul d⁻¹)
      (of_forall fun x w _ => hdiff w x)).2.differentiableAt.differentiableWithinAt

  let inputPower (z a : ℂ) : ℂ :=
    a * (‖a‖ : ℂ) ^ ((1 - z) / 3)

  have norm_inputPower (z a : ℂ) (hz : z.re < 4) :
      ‖inputPower z a‖ = ‖a‖ ^ ((4 - z.re) / 3) := by
    by_cases ha : a = 0
    · simp [inputPower, ha, zero_rpow (show (4 - z.re) / 3 ≠ 0 by linarith)]
    · have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
      rw [inputPower, norm_mul, norm_cpow_eq_rpow_re_of_pos hp]
      have he : ((1 - z) / (3 : ℂ)).re = (1 - z.re) / 3 := by
        rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
        simp
      rw [he, mul_comm, ← Real.rpow_add_one hp.ne']
      congr 1
      ring

  have inputPower_one (a : ℂ) : inputPower 1 a = a := by simp [inputPower]

  have inputPower_norm_le {z a : ℂ} {B : ℝ} (hz₁ : -2 ≤ z.re) (hz₂ : z.re < 4)
      (hB : 1 ≤ B) (ha : ‖a‖ ≤ B) : ‖inputPower z a‖ ≤ B ^ 2 := by
    rw [norm_inputPower z a hz₂, ← rpow_natCast]
    exact (rpow_le_rpow (norm_nonneg _) ha (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hB (by push_cast; linarith))

  let rawKer (ε : ℝ) (z : ℂ) (r : ℝ) : ℂ :=
    exp ((I - (ε : ℂ)) * r) * (r : ℂ) ^ (-z)

  have intg_rawKer (ε : ℝ) (z : ℂ) (hε : 0 < ε) (hz : z.re < 3) :
      Integrable (fun x : E3 => rawKer ε z ‖x‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure E3) (f := rawKer ε z)]
    have hdim : finrank ℝ E3 = 3 := by simp [E3, E]
    simp only [hdim, Nat.reduceSub]
    have hi := intg_laplace_power (2 - z) (phaseDen ε 0 0)
      (by simp; linarith) (by simpa [re_phaseDen] using hε)
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    unfold rawKer
    rw [real_smul, ofReal_pow, sub_eq_add_neg (2 : ℂ),
      cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hr)), cpow_two]
    unfold phaseDen
    simp only [ofReal_zero, zero_mul, sub_zero, mul_neg, ← neg_mul, neg_sub]
    ring

  let volumePair : Measure (E3 × E3) :=
    (volume : Measure E3).prod volume

  have intg_pairing {K F G : E3 → ℂ} (hK : Integrable K) (hF : Integrable F)
      (hG : Measurable G) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x, ‖G x‖ ≤ C) :
      Integrable (fun p : E3 × E3 => K p.1 * F p.2 * G (p.1 + p.2)) volumePair := by
    apply ((hK.norm.mul_prod hF.norm).mul_const C).mono'
    · apply AEStronglyMeasurable.mul (hK.1.comp_fst.mul hF.1.comp_snd)
      exact (hG.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable
    · filter_upwards [] with p
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg _) (by positivity)

  have pairing_eq_conv {K F G : E3 → ℂ} (hK : Integrable K) (hF : Integrable F)
      (hG : Measurable G) {C : ℝ} (hC : 0 ≤ C) (hg : ∀ x, ‖G x‖ ≤ C) :
      (∫ p : E3 × E3, K p.1 * F p.2 * G (p.1 + p.2) ∂volumePair) =
        ∫ x : E3, conv K F x * G x := by
    let T : E3 × E3 → ℂ := fun p => K p.1 * F p.2 * G (p.1 + p.2)
    have hp := measurePreserving_sub_prod (volume : Measure E3) (volume : Measure E3)
    let φ : E3 × E3 → E3 × E3 := fun p => (p.1 - p.2, p.2)
    have hφ : MeasurePreserving φ volumePair volumePair := hp
    have hI : Integrable T volumePair := intg_pairing hK hF hG hC hg
    have hEq : (∫ p, T p ∂volumePair) = ∫ p, T (φ p) ∂volumePair := by
      exact (hφ.integral_comp (by
        refine ⟨fun a b he => ?_, hφ.measurable, ?_⟩
        · have h1 := congrArg Prod.fst he
          have h2 := congrArg Prod.snd he
          change a.1 - a.2 = b.1 - b.2 at h1
          change a.2 = b.2 at h2
          exact Prod.ext (sub_left_injective (h2 ▸ h1)) h2
        · intro s hs
          have : φ '' s = (fun p : E3 × E3 => (p.1 + p.2, p.2)) ⁻¹' s := by
            ext p
            simp [φ, Set.mem_image, Prod.ext_iff, sub_eq_iff_eq_add, and_left_comm, and_assoc]
          rw [this]
          exact hs.preimage ((measurable_fst.add measurable_snd).prodMk measurable_snd))
        T).symm
    rw [hEq]
    calc
      (∫ p, T (φ p) ∂volumePair) = ∫ x : E3, ∫ y : E3, T (φ (x, y)) :=
        integral_prod (T ∘ φ) (hφ.integrable_comp_of_integrable hI)
      _ = _ := by
        simp_rw [T, φ, sub_add_cancel, integral_mul_const, conv, convolution_eq_swap,
          mul_apply']

  let admissible (f : E3 → ℂ) : Prop :=
    Measurable f ∧ (∃ B : ℝ, 1 ≤ B ∧ ∀ x, ‖f x‖ ≤ B) ∧
      ∀ p : ℝ, 1 / 2 ≤ p → Integrable (fun x => ‖f x‖ ^ p)

  let mass (f : E3 → ℂ) : ℝ := ∫ x, ‖f x‖ ^ (4 / 3 : ℝ)

  have mass_nonneg (f : E3 → ℂ) : 0 ≤ mass f :=
    integral_nonneg fun _ => by positivity

  have inputPower_meas (z : ℂ) {f : E3 → ℂ} (hf : Measurable f) :
      Measurable (fun x => inputPower z (f x)) := by
    unfold inputPower
    fun_prop

  have inputPower_intg (z : ℂ) {f : E3 → ℂ} (hf : admissible f)
      (hz : z.re ≤ 5 / 2) : Integrable (fun x => inputPower z (f x)) := by
    apply (integrable_norm_iff (inputPower_meas z hf.1).aestronglyMeasurable).mp
    have he : (4 - z.re) / 3 ≥ 1 / 2 := by linarith
    simpa only [norm_inputPower z _ (by linarith : z.re < 4)] using hf.2.2 _ he

  have admissible_of {f : E3 → ℂ} (hf : Continuous f)
      (hs : HasCompactSupport f) : admissible f := by
    have hb := hf.norm.bddAbove_range_of_hasCompactSupport hs.norm
    obtain ⟨B, hB⟩ := hb
    refine ⟨hf.measurable, ⟨max 1 B, le_max_left _ _, fun x => ?_⟩, ?_⟩
    · exact (hB ⟨x, rfl⟩).trans (le_max_right _ _)
    · intro p hp
      apply Continuous.integrable_of_hasCompactSupport
      · exact hf.norm.rpow_const (fun _ => Or.inr (by linarith))
      · exact hs.comp_left (g := fun w : ℂ => ‖w‖ ^ p)
          (by simp [zero_rpow (by linarith : p ≠ 0)])

  have integral_inputPower_right (z : ℂ) (hz : z.re = 2) (f : E3 → ℂ) :
      (∫ x, ‖inputPower z (f x)‖ ^ (2 : ℝ)) = mass f := by
    unfold mass
    congr 1
    funext x
    rw [norm_inputPower z _ (by linarith), ← rpow_mul (norm_nonneg _), hz]
    norm_num

  have integrand_exponential (ε : ℝ) (z a b : ℂ) (r : ℝ) (hr : 0 < r) :
      rawKer ε z r * inputPower z a * inputPower z b =
        rawKer ε 0 r * inputPower 0 a * inputPower 0 b *
          cexp (((-log r - (log ‖a‖ + log ‖b‖) / 3 : ℝ) : ℂ) * z) := by
    by_cases ha : a = 0
    · simp [ha, inputPower]
    by_cases hb : b = 0
    · simp [hb, inputPower]
    simp only [rawKer, inputPower, neg_zero, cpow_zero, mul_one, sub_zero]
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)),
      ← ofReal_log hr.le, ← ofReal_log (norm_nonneg a),
      ← ofReal_log (norm_nonneg b)]
    push_cast
    simp only [← mul_assoc]
    have hex (x y w : ℂ) :
        cexp (x * -z) * cexp (y * ((1 - z) / 3)) * cexp (w * ((1 - z) / 3)) =
          cexp (y * (1 / 3)) * cexp (w * (1 / 3)) * cexp ((-x - (y + w) / 3) * z) := by
      simp only [← exp_add]
      congr 1
      ring
    calc
      _ = cexp ((I - ↑ε) * ↑r) * a * b *
          (cexp (↑(log r) * -z) * cexp (↑(log ‖a‖) * ((1 - z) / 3)) *
            cexp (↑(log ‖b‖) * ((1 - z) / 3))) := by ring
      _ = _ := by rw [hex]; ring

  let pairing (ε : ℝ) (f g : E3 → ℂ) (z : ℂ) : ℂ :=
    ∫ p : E3 × E3, rawKer ε z ‖p.1‖ *
      inputPower z (f p.2) * inputPower z (g (p.1 + p.2)) ∂volumePair

  let gauss (z : ℂ) : ℂ := cexp ((z - 1) ^ 2)

  have norm_gauss (z : ℂ) (hz : 0 ≤ z.re ∧ z.re ≤ 2) :
      ‖gauss z‖ ≤ exp (1 - z.im ^ 2) := by
    rw [gauss, norm_exp, pow_two, cMul_re]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero]
    apply exp_le_exp.mpr
    nlinarith [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]

  have gauss_growth (t a : ℝ) (ha : 0 ≤ a) :
      exp (1 - t ^ 2) * (1 + |t|) * exp (a * |t|) ≤
        exp (1 + (a + 1) ^ 2) := by
    calc
      _ ≤ exp (1 - t ^ 2) * exp |t| * exp (a * |t|) := by
        gcongr
        linarith [add_one_le_exp |t|]
      _ ≤ _ := by
        rw [← exp_add, ← exp_add]
        apply exp_le_exp.mpr
        nlinarith [sq_nonneg (|t| - (a + 1) / 2), sq_abs t, sq_nonneg (a + 1)]

  have pairing_intg (ε : ℝ) {f g : E3 → ℂ} (hε : 0 < ε) (hf : admissible f)
      (hg : admissible g) {z : ℂ} (hlo : -2 ≤ z.re) (hhi : z.re ≤ 5 / 2) :
      Integrable (fun p : E3 × E3 => rawKer ε z ‖p.1‖ *
        inputPower z (f p.2) * inputPower z (g (p.1 + p.2))) volumePair := by
    obtain ⟨B, hB, hBg⟩ := hg.2.1
    have hz3 : z.re < 3 := by linarith
    have hz4 : z.re < 4 := by linarith
    let K := fun x : E3 => rawKer ε z ‖x‖
    let F := fun x : E3 => inputPower z (f x)
    let G := fun x : E3 => inputPower z (g x)
    have hK : Integrable K := intg_rawKer ε z hε hz3
    have hF : Integrable F := inputPower_intg z hf hhi
    have hG : Measurable G := inputPower_meas z hg.1
    have hGB (x : E3) : ‖G x‖ ≤ B ^ 2 := inputPower_norm_le hlo hz4 hB (hBg x)
    change Integrable (fun p : E3 × E3 => K p.1 * F p.2 * G (p.1 + p.2)) volumePair
    exact @intg_pairing K F G hK hF hG (B ^ 2) (sq_nonneg B) hGB

  have exponential_integrand_bound {X : Type} (b : X → ℂ) (c : X → ℝ)
      {l u : ℝ} {z : ℂ} (hl : l ≤ z.re) (hu : z.re ≤ u) (x : X) :
      ‖b x * cexp (c x * z)‖ ≤
        ‖b x * cexp (c x * (l : ℂ))‖ + ‖b x * cexp (c x * (u : ℂ))‖ := by
    simp only [norm_mul, norm_exp, cMul_re, cOfReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← mul_add]
    gcongr
    rcases le_or_gt 0 (c x) with h | h
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu h)).trans
        (le_add_of_nonneg_left (exp_pos _).le)
    · exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl h.le)).trans
        (le_add_of_nonneg_right (exp_pos _).le)

  have pairing_diff_bounded (ε : ℝ) {f g : E3 → ℂ} (hε : 0 < ε)
      (hf : admissible f) (hg : admissible g) :
      DiffContOnCl ℂ (pairing ε f g) (verticalStrip 0 2) ∧
        BddAbove ((norm ∘ pairing ε f g) '' verticalClosedStrip 0 2) := by
    let b := fun p : E3 × E3 =>
      rawKer ε 0 ‖p.1‖ * inputPower 0 (f p.2) * inputPower 0 (g (p.1 + p.2))
    let c := fun p : E3 × E3 =>
      -log ‖p.1‖ - (log ‖f p.2‖ + log ‖g (p.1 + p.2)‖) / 3
    let F := fun (z : ℂ) (p : E3 × E3) => b p * cexp (c p * z)
    have hf' := hf.1
    have hg' := hg.1
    have hb : Measurable b := by
      unfold b rawKer inputPower
      fun_prop
    have hc : Measurable c := by unfold c; fun_prop
    have hne : ∀ᵐ p ∂volumePair, p.1 ≠ (0 : E3) := by
      have hm : MeasurableSet {p : E3 × E3 | p.1 ≠ (0 : E3)} :=
        measurable_fst (measurableSet_singleton (0 : E3)).compl
      exact (Measure.ae_prod_iff_ae_ae hm).2 (by
        filter_upwards [(volume : Measure E3).ae_ne 0] with x hx
        exact of_forall fun _ => hx)
    have hF (z : ℂ) : (fun p : E3 × E3 => rawKer ε z ‖p.1‖ *
      inputPower z (f p.2) * inputPower z (g (p.1 + p.2))) =ᵐ[volumePair] F z := by
      filter_upwards [hne] with p hp
      exact integrand_exponential ε z _ _ _ (norm_pos_iff.mpr hp)
    have hEq (z : ℂ) : pairing ε f g z = ∫ p, F z p ∂volumePair :=
      integral_congr_ae (hF z)
    have hl : Integrable (F (-1 : ℂ)) volumePair :=
      (pairing_intg ε hε hf hg (by norm_num) (by norm_num)).congr (hF _)
    have hu : Integrable (F ((5 / 2 : ℝ) : ℂ)) volumePair :=
      (pairing_intg ε hε hf hg (by norm_num) (by norm_num)).congr (hF _)
    have hd : DifferentiableOn ℂ (pairing ε f g) {z | -1 < z.re ∧ z.re < 5 / 2} := by
      rw [funext hEq]
      exact exponential_integral_diff volumePair b c hb hc
        (l := -1) (u := 5/2) (by simpa [F] using hl) hu
    have hclosed : IsClosed (verticalClosedStrip 0 2) :=
      isClosed_Icc.preimage continuous_re
    have hsub : closure (verticalStrip 0 2) ⊆ verticalClosedStrip 0 2 :=
      closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩) hclosed
    refine ⟨⟨hd.mono (fun _ hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩),
      hd.continuousOn.mono (fun z hz => ?_)⟩, ?_⟩
    · have h : 0 ≤ z.re ∧ z.re ≤ 2 := hsub hz
      constructor <;> linarith [h.1, h.2]
    · refine ⟨∫ p, (‖F (-1) p‖ + ‖F ((5 / 2 : ℝ) : ℂ) p‖) ∂volumePair, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      change 0 ≤ z.re ∧ z.re ≤ 2 at hz
      rw [Function.comp_apply, hEq]
      apply (norm_integral_le_integral_norm _).trans
      apply integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
        (hl.norm.add hu.norm)
      filter_upwards [] with p
      have hp := exponential_integrand_bound b c (by linarith [hz.1] : -1 ≤ z.re)
        (by linarith [hz.2] : z.re ≤ 5/2) p
      simpa [F] using hp

  have norm_two_sub (z : ℂ) (hz : 0 ≤ z.re ∧ z.re ≤ 2) :
      ‖2 - z‖ ≤ 2 + |z.im| := by
    have he : 2 - z = ((2 - z.re : ℝ) : ℂ) + (-(z.im : ℂ)) * I := by
      apply Complex.ext <;> simp [cMul_re, mul_im]
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_I, mul_one, norm_neg, norm_real, norm_real,
      norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith [hz.2] : 0 ≤ 2 - z.re)]
    linarith [hz.1]

  have norm_rawKer_left (ε : ℝ) (z : ℂ) (r : ℝ) (hε : 0 < ε)
      (hz : z.re = 0) (hr : 0 ≤ r) : ‖rawKer ε z r‖ ≤ 1 := by
    rw [rawKer, norm_mul, norm_exp]
    have he : ((I - (ε : ℂ)) * (r : ℂ)).re = -ε * r := by
      simp [cMul_re]
    rw [he]
    have hp : ‖(r : ℂ) ^ (-z)‖ ≤ 1 := by
      rcases hr.eq_or_lt with h | h
      · subst r
        by_cases hz' : z = 0 <;> simp [hz']
      · rw [norm_cpow_eq_rpow_re_of_pos h, Complex.neg_re, hz, neg_zero, Real.rpow_zero]
    exact mul_le_one₀ (exp_le_one_iff.mpr (by nlinarith [mul_nonneg hε.le hr]))
      (norm_nonneg _) hp

  have norm_pairing_left (ε : ℝ) {f g : E3 → ℂ} {z : ℂ} (hε : 0 < ε)
      (hf : admissible f) (hg : admissible g) (hz : z.re = 0) :
      ‖pairing ε f g z‖ ≤ mass f * mass g := by
    obtain ⟨B, hB, hBg⟩ := hg.2.1
    let F := fun x => inputPower z (f x)
    let G := fun x => inputPower z (g x)
    have hF : Integrable F := inputPower_intg z hf (by rw [hz]; norm_num)
    have hG : Integrable G := inputPower_intg z hg (by rw [hz]; norm_num)
    change ‖∫ p : E3 × E3, rawKer ε z ‖p.1‖ * F p.2 * G (p.1 + p.2) ∂volumePair‖ ≤ _
    rw [pairing_eq_conv (intg_rawKer ε z hε (by rw [hz]; norm_num)) hF
      (inputPower_meas z hg.1) (sq_nonneg B)
      (fun x => inputPower_norm_le (by rw [hz]; norm_num) (by rw [hz]; norm_num) hB (hBg x))]
    have hmF : (∫ x, ‖F x‖) = mass f := by
      simp [F, mass, norm_inputPower z _ (by rw [hz]; norm_num), hz]
    have hmG : (∫ x, ‖G x‖) = mass g := by
      simp [G, mass, norm_inputPower z _ (by rw [hz]; norm_num), hz]
    have hconv (x : E3) : ‖conv (fun u => rawKer ε z ‖u‖) F x‖ ≤ mass f := by
      rw [conv, convolution_eq_swap]
      apply (norm_integral_le_integral_norm _).trans
      rw [← hmF]
      apply integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) hF.norm
      filter_upwards [] with y
      simp only [mul_apply', norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_rawKer_left ε z _ hε hz (norm_nonneg _))
    apply (norm_integral_le_integral_norm _).trans
    rw [← hmG, ← integral_const_mul]
    apply integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
      (hG.norm.const_mul _)
    filter_upwards [] with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hconv x) (norm_nonneg _)

  have pairing_damping_eq (ε : ℝ) {f g : E3 → ℂ} (hε : 0 < ε)
      (hf : admissible f) (hg : admissible g) {z : ℂ} (hlo : -2 ≤ z.re)
      (hhi : z.re ≤ 5 / 2) :
      (2 - z) * pairing ε f g z =
        ∫ x, conv (fun y => dampingFamily ε z ‖y‖) (fun y => inputPower z (f y)) x *
          inputPower z (g x) := by
    unfold pairing
    rw [← integral_const_mul]
    simp_rw [dampingFamily, rawKer, ← mul_assoc]
    obtain ⟨B, hB, hBg⟩ := hg.2.1
    simpa only [dampingFamily, mul_assoc] using
      pairing_eq_conv (intg_dampingFamily ε z hε (by linarith))
        (inputPower_intg z hf hhi) (inputPower_meas z hg.1) (sq_nonneg B)
        (fun x => inputPower_norm_le hlo (by linarith) hB (hBg x))

  let twoSize (f : E3 → ℂ) : ℝ := (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)

  have twoSize_nonneg (f : E3 → ℂ) : 0 ≤ twoSize f := by
    unfold twoSize
    positivity

  have eLpNorm_two {f : E3 → ℂ} (hf : MemLp f 2 volume) :
      eLpNorm f 2 volume = enOfReal (twoSize f) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [twoSize, one_div]

  let endpointM (z : ℂ) : ℝ := (8 * π) * (1 + |z.im|) * exp (π * |z.im|)

  have norm_pairing_right (ε : ℝ) {f g : E3 → ℂ} {z : ℂ} (hε : 0 < ε)
      (hf : admissible f) (hg : admissible g) (hz : z.re = 2) :
      ‖(2 - z) * pairing ε f g z‖ ≤
        endpointM z * mass f ^ (1 / 2 : ℝ) * mass g ^ (1 / 2 : ℝ) := by
    let K := fun x : E3 => dampingFamily ε z ‖x‖
    let F := fun x => inputPower z (f x)
    let G := fun x => inputPower z (g x)
    let T := conv K F
    have hK : Integrable K := intg_dampingFamily ε z hε (by linarith)
    have hF : Integrable F := inputPower_intg z hf (by linarith)
    have hG : Integrable G := inputPower_intg z hg (by linarith)
    obtain ⟨B, hB, hfB⟩ := hf.2.1
    obtain ⟨D, hD, hgD⟩ := hg.2.1
    have hFB : ∀ x, ‖F x‖ ≤ B ^ 2 :=
      fun x => inputPower_norm_le (by linarith) (by linarith) hB (hfB x)
    have hGB : ∀ x, ‖G x‖ ≤ D ^ 2 :=
      fun x => inputPower_norm_le (by linarith) (by linarith) hD (hgD x)
    have hF2 := memLp_two F hF _ hFB
    have hG2 := memLp_two G hG _ hGB
    have hT : Integrable T := hK.integrable_convolution _ hF
    have hT2 := memLp_two T hT _
      (fun x => pointwise_conv_le K F x _ (sq_nonneg B) hK hFB)
    have hM : 0 ≤ endpointM z := by unfold endpointM; positivity
    let M : ℝ≥0 := ⟨endpointM z, hM⟩
    have hL := l2_conv_le K F hK hF hF2 _ (sq_nonneg B) hFB M
      (damping_fourier_endpoint ε z hε hz)
    change eLpNorm T 2 volume ≤ (M : ℝ≥0∞) * eLpNorm F 2 volume at hL
    have hMT : enOfReal (endpointM z) = (M : ℝ≥0∞) := by
      rw [ofReal_eq_coe_nnreal hM]
      rfl
    rw [eLpNorm_two hT2, eLpNorm_two hF2, ← hMT,
      ← ENNReal.ofReal_mul hM] at hL
    have hsize : twoSize T ≤ endpointM z * twoSize F :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (twoSize_nonneg _))).1 hL
    have hh : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
    have hh' := integral_mul_norm_le_Lp_mul_Lq hh
      (by simpa using hT2) (by simpa using hG2)
    rw [pairing_damping_eq ε hε hf hg (by linarith) (by linarith)]
    change ‖∫ x, T x * G x‖ ≤ _
    calc
      _ ≤ ∫ x, ‖T x‖ * ‖G x‖ := by
        simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => T x * G x)
      _ ≤ twoSize T * twoSize G := hh'
      _ ≤ _ := by
        have heF : twoSize F = mass f ^ (1 / 2 : ℝ) := by
          unfold twoSize
          rw [integral_inputPower_right z hz]
        have heG : twoSize G = mass g ^ (1 / 2 : ℝ) := by
          unfold twoSize
          rw [integral_inputPower_right z hz]
        rw [← heF, ← heG]
        exact mul_le_mul_of_nonneg_right hsize (twoSize_nonneg _)

  let stripConstant : ℝ :=
    (2 + 8 * π) * exp (1 + (π + 1) ^ 2)

  have stripConstant_nonneg : 0 ≤ stripConstant := by unfold stripConstant; positivity

  have left_strip_factor (z : ℂ) (hz : 0 ≤ z.re ∧ z.re ≤ 2) :
      ‖gauss z‖ * ‖2 - z‖ ≤ stripConstant := by
    calc
      _ ≤ exp (1 - z.im ^ 2) * (2 + |z.im|) :=
        mul_le_mul (norm_gauss z hz) (norm_two_sub z hz) (norm_nonneg _) (by positivity)
      _ ≤ 2 * (exp (1 - z.im ^ 2) * (1 + |z.im|)) := by
        rw [← mul_assoc, mul_comm 2, mul_assoc]
        gcongr
        linarith [abs_nonneg z.im]
      _ ≤ stripConstant := by
        have h := gauss_growth z.im 0 (by norm_num)
        norm_num at h
        unfold stripConstant
        apply (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans
        gcongr
        · linarith [pi_pos]
        · nlinarith [pi_pos, sq_nonneg π]

  have right_strip_factor (z : ℂ) (hz : 0 ≤ z.re ∧ z.re ≤ 2) :
      ‖gauss z‖ * endpointM z ≤ stripConstant := by
    have h := gauss_growth z.im π pi_pos.le
    unfold endpointM stripConstant
    calc
      _ ≤ exp (1 - z.im ^ 2) * ((8 * π) * (1 + |z.im|) *
          exp (π * |z.im|)) :=
        mul_le_mul_of_nonneg_right (norm_gauss z hz) (by positivity)
      _ = (8 * π) * (exp (1 - z.im ^ 2) * (1 + |z.im|) *
          exp (π * |z.im|)) := by ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8 * π)).trans
        gcongr
        linarith

  have pairing_interpolation (ε : ℝ) {f g : E3 → ℂ} (hε : 0 < ε)
      (hf : admissible f) (hg : admissible g) :
      ‖pairing ε f g 1‖ ≤ stripConstant *
        mass f ^ (3 / 4 : ℝ) * mass g ^ (3 / 4 : ℝ) := by
    let H := fun z : ℂ => gauss z * (2 - z) * pairing ε f g z
    obtain ⟨hd, B, hB⟩ := pairing_diff_bounded ε hε hf hg
    have hdH : DiffContOnCl ℂ H (verticalStrip 0 2) := by
      have hg' : Differentiable ℂ gauss := by unfold gauss; fun_prop
      have hlin : Differentiable ℂ (fun z : ℂ => 2 - z) := by fun_prop
      exact ⟨(hg'.differentiableOn.mul hlin.differentiableOn).mul hd.differentiableOn,
        (hg'.continuous.continuousOn.mul hlin.continuous.continuousOn).mul hd.continuousOn⟩
    have hBH : BddAbove ((norm ∘ H) '' verticalClosedStrip 0 2) := by
      refine ⟨stripConstant * B, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      change ‖H z‖ ≤ _
      simp only [H, norm_mul]
      have hz' : 0 ≤ z.re ∧ z.re ≤ 2 := hz
      exact mul_le_mul (left_strip_factor z hz') (hB ⟨z, hz, rfl⟩) (norm_nonneg _)
        stripConstant_nonneg
    have h0 : ∀ z ∈ re ⁻¹' {0}, ‖H z‖ ≤ stripConstant * mass f * mass g := by
      intro z hz
      have hz' : z.re = 0 := hz
      simp only [H, norm_mul]
      rw [mul_assoc stripConstant]
      exact mul_le_mul (left_strip_factor z (by rw [hz']; norm_num))
        (norm_pairing_left ε hε hf hg hz') (norm_nonneg _) stripConstant_nonneg
    have h2 : ∀ z ∈ re ⁻¹' {2}, ‖H z‖ ≤
        stripConstant * mass f ^ (1 / 2 : ℝ) * mass g ^ (1 / 2 : ℝ) := by
      intro z hz
      have hz' : z.re = 2 := hz
      change ‖gauss z * (2 - z) * pairing ε f g z‖ ≤ _
      rw [mul_assoc, norm_mul]
      apply mul_le_mul_of_nonneg_left (norm_pairing_right ε hε hf hg hz') (norm_nonneg _) |>.trans
      rw [show ‖gauss z‖ * (endpointM z * mass f ^ (1 / 2 : ℝ) * mass g ^ (1 / 2 : ℝ)) =
        (‖gauss z‖ * endpointM z) * mass f ^ (1 / 2 : ℝ) * mass g ^ (1 / 2 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (right_strip_factor z (by rw [hz']; norm_num))
          (rpow_nonneg (mass_nonneg _) _)) (rpow_nonneg (mass_nonneg _) _)
    have hi := norm_le_interp_of_mem_verticalClosedStrip' (z := (1 : ℂ))
      (by norm_num : (0 : ℝ) < 2) (by norm_num [verticalClosedStrip]) hdH hBH h0 h2
    have hcoeff : (1 : ℝ) - ((1 : ℂ).re - 0) / (2 - 0) = 1 / 2 := by norm_num
    rw [hcoeff, show ((1 : ℂ).re - 0) / (2 - 0 : ℝ) = 1 / 2 by norm_num] at hi
    have hH : H 1 = pairing ε f g 1 := by norm_num [H, gauss]
    rw [hH] at hi
    apply hi.trans_eq
    simp only [mul_rpow stripConstant_nonneg (mass_nonneg _),
      mul_rpow (mul_nonneg stripConstant_nonneg (mass_nonneg _)) (mass_nonneg _),
      mul_rpow stripConstant_nonneg (rpow_nonneg (mass_nonneg _) _),
      mul_rpow (mul_nonneg stripConstant_nonneg (rpow_nonneg (mass_nonneg _) _))
        (rpow_nonneg (mass_nonneg _) _),
      ← rpow_mul (mass_nonneg _)]
    rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
    calc
      _ = (stripConstant ^ (1 / 2 : ℝ) * stripConstant ^ (1 / 2 : ℝ)) *
          (mass f ^ (1 / 2 : ℝ) * mass f ^ (1 / 4 : ℝ)) *
          (mass g ^ (1 / 2 : ℝ) * mass g ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by
        rw [← rpow_add_of_nonneg stripConstant_nonneg (by norm_num : (0 : ℝ) < 1 / 2).le
          (by norm_num : (0 : ℝ) < 1 / 2).le,
          ← rpow_add_of_nonneg (mass_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2).le
            (by norm_num : (0 : ℝ) < 1 / 4).le,
          ← rpow_add_of_nonneg (mass_nonneg _) (by norm_num : (0 : ℝ) < 1 / 2).le
            (by norm_num : (0 : ℝ) < 1 / 4).le]
        norm_num

  let cubicDual (T : E3 → ℂ) (x : E3) : ℂ :=
    star (T x) * ((‖T x‖ ^ 2 : ℝ) : ℂ)

  have norm_cubicDual (T : E3 → ℂ) (x : E3) :
      ‖cubicDual T x‖ = ‖T x‖ ^ 3 := by
    rw [cubicDual, norm_mul, norm_star, norm_real, norm_of_nonneg (sq_nonneg _)]
    ring

  have intg_norm_power {T : E3 → ℂ} (hT : Integrable T) {B : ℝ} (hB : 1 ≤ B)
      (hTb : ∀ x, ‖T x‖ ≤ B) {p : ℝ} (hp : 1 ≤ p) :
      Integrable (fun x => ‖T x‖ ^ p) := by
    refine (hT.norm.const_mul (B ^ (p - 1))).mono'
      (hT.1.norm.aemeasurable.pow_const p).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _),
      show p = (p - 1) + 1 by ring,
      rpow_add_of_nonneg (norm_nonneg _) (by linarith) zero_le_one, rpow_one]
    have hb := rpow_le_rpow (norm_nonneg (T x)) (hTb x) (sub_nonneg.mpr hp)
    rw [show (p - 1 + 1 - 1) = p - 1 by ring]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

  have admissible_cubicDual {T : E3 → ℂ} (hT : Integrable T) (hm : Measurable T)
      {B : ℝ} (hB : 1 ≤ B) (hTb : ∀ x, ‖T x‖ ≤ B) : admissible (cubicDual T) := by
    have hB3 : 1 ≤ B ^ 3 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hB 3
      simpa using hh
    refine ⟨?_, ⟨B ^ 3, hB3, fun x => ?_⟩, ?_⟩
    · unfold cubicDual
      fun_prop
    · rw [norm_cubicDual]
      exact pow_le_pow_left₀ (norm_nonneg _) (hTb x) _
    · intro p hp
      simp_rw [norm_cubicDual, ← rpow_natCast ‖T _‖, ← rpow_mul (norm_nonneg _)]
      simpa only [Nat.cast_ofNat] using
        (intg_norm_power hT hB hTb (p := 3 * p) (by linarith))

  have memLp_four_pow {T : E3 → ℂ} (hT : Integrable T) {B : ℝ} (hB : 1 ≤ B)
      (hTb : ∀ x, ‖T x‖ ≤ B) : MemLp T 4 volume := by
    apply (integrable_norm_rpow_iff hT.1 (by norm_num) (by norm_num)).1
    simpa using intg_norm_power hT hB hTb (p := 4) (by norm_num)

  have eLpNorm_four_eq {T : E3 → ℂ} (hT : MemLp T 4 volume) :
      eLpNorm T 4 volume = enOfReal ((∫ x, ‖T x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [hT.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [one_div]

  have eLpNorm_four {f : E3 → ℂ} (hf : admissible f) :
      eLpNorm f (4 / 3) volume = enOfReal (mass f ^ (3 / 4 : ℝ)) := by
    have h0 : (4 / 3 : ℝ≥0∞) ≠ 0 := by simp
    have htop : (4 / 3 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    have hReal : (4 / 3 : ℝ≥0∞).toReal = 4 / 3 := by norm_num [ENNReal.toReal_div]
    have h := (integrable_norm_rpow_iff hf.1.aestronglyMeasurable h0 htop).1
      (by rw [hReal]; exact hf.2.2 _ (by norm_num))
    rw [h.eLpNorm_eq_integral_rpow_norm h0 htop, hReal, mass]
    norm_num

  have damped_kernel_bound (ε : ℝ) (hε : 0 < ε) {f : E3 → ℂ} (hf : Continuous f)
      (hs : HasCompactSupport f) :
      eLpNorm (conv (fun y => dampingFamily ε 1 ‖y‖) f) 4 volume ≤
        enOfReal stripConstant * eLpNorm f (4 / 3) volume := by
    let K := fun x : E3 => dampingFamily ε 1 ‖x‖
    let T := conv K f
    let g := cubicDual T
    have hfa := admissible_of hf hs
    obtain ⟨B, hB, hfb⟩ := hfa.2.1
    have hK : Integrable K := intg_dampingFamily ε 1 hε (by norm_num)
    have hfi : Integrable f := hf.integrable_of_hasCompactSupport hs
    have hTi : Integrable T := hK.integrable_convolution _ hfi
    have hTc : Continuous T :=
      hs.continuous_convolution_right _ hK.locallyIntegrable hf
    let D : ℝ := max 1 (B * ∫ x, ‖K x‖)
    have hD : 1 ≤ D := le_max_left _ _
    have hTB (x : E3) : ‖T x‖ ≤ D :=
      (pointwise_conv_le K f x B (by linarith) hK hfb).trans (le_max_right _ _)
    have hg : admissible g := admissible_cubicDual hTi hTc.measurable hD hTB
    have hp := pairing_interpolation ε hε hfa hg
    have hpeq := pairing_damping_eq ε hε hfa hg (z := 1) (by norm_num) (by norm_num)
    norm_num only [inputPower_one, show (2 - 1 : ℂ) = 1 by norm_num, one_mul] at hpeq
    change pairing ε f g 1 = ∫ x, T x * g x at hpeq
    let A : ℝ := ∫ x, ‖T x‖ ^ (4 : ℝ)
    have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
    have hmg : mass g = A := by
      unfold mass A
      simp_rw [g, norm_cubicDual, ← rpow_natCast ‖T _‖, ← rpow_mul (norm_nonneg _)]
      norm_num
    have hAp : (∫ x, T x * g x) = (A : ℂ) := by
      calc
        _ = ∫ x : E3, ((‖T x‖ ^ (4 : ℝ) : ℝ) : ℂ) := by
          apply integral_congr_ae
          filter_upwards [] with x
          change T x * (star (T x) * ((‖T x‖ ^ 2 : ℝ) : ℂ)) =
            ((‖T x‖ ^ (4 : ℝ) : ℝ) : ℂ)
          have he : T x * star (T x) = (‖T x‖ : ℂ) ^ 2 := Complex.mul_conj' (T x)
          rw [← mul_assoc, he, show (4 : ℝ) = (4 : ℕ) by norm_num,
            rpow_natCast, ofReal_pow, ofReal_pow]
          ring
        _ = _ := integral_complex_ofReal
    rw [hpeq, hAp, norm_real, norm_of_nonneg hA, hmg] at hp
    have hest : A ^ (1 / 4 : ℝ) ≤ stripConstant * mass f ^ (3 / 4 : ℝ) := by
      rcases hA.eq_or_lt with hAz | hAp
      · rw [← hAz, zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
        exact mul_nonneg stripConstant_nonneg (rpow_nonneg (mass_nonneg _) _)
      · have hP := Real.rpow_pos_of_pos hAp (3 / 4 : ℝ)
        apply ((le_div_iff₀ hP).2 ?_).trans ((div_le_iff₀ hP).2 hp)
        rw [← rpow_add hAp]
        norm_num
    change eLpNorm T 4 volume ≤ _
    rw [eLpNorm_four_eq (memLp_four_pow hTi hD hTB), eLpNorm_four hfa,
      ← ENNReal.ofReal_mul stripConstant_nonneg]
    exact ofReal_le_ofReal hest

  let normalizer : ℂ := (((4 * π : ℝ) : ℂ))⁻¹

  have norm_normalizer : ‖normalizer‖ ≤ 1 := by
    rw [normalizer, norm_inv, norm_real,
      norm_of_nonneg (by positivity : 0 ≤ 4 * π)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

  have outgoing_norm (x : E3) : ‖rawKer 0 1 ‖x‖‖ = ‖x‖⁻¹ := by
    rw [rawKer, norm_mul, norm_exp, cpow_neg_one, norm_inv, norm_real,
      norm_of_nonneg (norm_nonneg _)]
    simp [cMul_re]

  have core_eq_kernel (f : E3 → ℂ) (x y : E3) :
      core f x y = (normalizer * rawKer 0 1 ‖x - y‖) * f y := by
    unfold core normalizer rawKer
    rw [cpow_neg_one, ofReal_mul, div_eq_mul_inv, mul_inv]
    simp only [ofReal_zero, sub_zero]
    ring

  have core_intg {f : E3 → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) (x : E3) :
      Integrable (core f x) := by
    let K := fun y : E3 => normalizer * rawKer 0 1 ‖y‖
    have hm : Measurable K := by unfold K rawKer; fun_prop
    have hK : LocallyIntegrable K volume := by
      have hd : finrank ℝ E3 = 3 := by simp [E3, E]
      refine locallyIntegrable_of_norm_le_rpow (μ := (volume : Measure E3))
        (by rw [hd]; norm_num) (C := 1) (α := 1) (by rw [hd]; norm_num) ?_ hm.aestronglyMeasurable
      filter_upwards [] with y
      change ‖normalizer * rawKer 0 1 ‖y‖‖ ≤ 1 * ‖y‖ ^ (-1 : ℝ)
      rw [norm_mul, outgoing_norm, rpow_neg_one, one_mul]
      exact mul_le_of_le_one_left (by positivity) norm_normalizer
    have h := (hs.convolutionExists_right (mul ℂ ℂ) hK hf x).integrable_swap
    have hEq : (fun t => K (x - t) * f t) = core f x :=
      funext fun t => (core_eq_kernel f x t).symm
    simpa only [mul_apply', hEq] using h

  let epsilon (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

  have reg_eq (n : ℕ) (f : E3 → ℂ) :
      reg n f =
        normalizer • conv (fun y => dampingFamily (epsilon n) 1 ‖y‖) f := by
    funext x
    change (∫ y : E3, (damp n x y : ℂ) * core f x y) =
      normalizer * conv (fun y => dampingFamily (epsilon n) 1 ‖y‖) f x
    rw [conv, convolution_eq_swap, ← integral_const_mul]
    congr 1
    funext y
    rw [core_eq_kernel, mul_apply']
    simp only [dampingFamily, rawKer, show (2 - 1 : ℂ) = 1 by norm_num, one_mul,
      ofReal_zero, sub_zero, damp, epsilon, ofReal_exp]
    push_cast
    rw [show (-‖x - y‖ : ℂ) * (1 / ((n : ℂ) + 1)) =
        -(1 / ((n : ℂ) + 1)) * (‖x - y‖ : ℂ) by ring,
      show (I - 1 / ((n : ℂ) + 1)) * (‖x - y‖ : ℂ) =
        I * (‖x - y‖ : ℂ) + (-(1 / ((n : ℂ) + 1))) * (‖x - y‖ : ℂ) by ring,
      exp_add]
    ring

  have reg_tendsto_out {f : E3 → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) (x : E3) :
      Tendsto (fun n => reg n f x) atTop (𝓝 (out f x)) := by
    unfold reg out
    refine tendsto_integral_of_dominated_convergence (fun y => ‖core f x y‖)
      (fun n => ?_) (core_intg hf hs x).norm (fun n => ?_) ?_
    · apply AEStronglyMeasurable.mul ?_ (core_intg hf hs x).1
      apply aeMeas
      unfold damp
      fun_prop
    · filter_upwards [] with y
      rw [norm_mul, norm_real, damp, norm_of_nonneg (exp_pos _).le]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _))
        (by positivity))
    · filter_upwards [] with y
      have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h₁ : Tendsto (fun n : ℕ => -‖x - y‖ * (1 / ((n : ℝ) + 1))) atTop
          (𝓝 (-‖x - y‖ * 0)) := tendsto_const_nhds.mul hε
      have h₂ := (Real.continuous_exp.tendsto _).comp h₁
      have h := (Complex.continuous_ofReal.tendsto _).comp h₂
      simpa only [Function.comp_def, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
        damp] using h.mul_const (core f x y)

  let C : ℝ≥0 := ⟨stripConstant, stripConstant_nonneg⟩
  refine ⟨C, fun f hf => ?_⟩
  have hfc : Continuous f := hf.1.continuous
  have hfs := hf.2
  have hK (n : ℕ) :
      Integrable (fun y : E3 => dampingFamily (epsilon n) 1 ‖y‖) :=
    intg_dampingFamily _ _ (by unfold epsilon; positivity) (by norm_num)
  have hreg (n : ℕ) : AEStronglyMeasurable (reg n f) volume := by
    rw [reg_eq]
    have hc := hfs.continuous_convolution_right (mul ℂ ℂ)
      (hK n).locallyIntegrable hfc
    exact (continuous_const.smul hc).aestronglyMeasurable
  apply (Lp.eLpNorm_lim_le_liminf_eLpNorm hreg _
    (of_forall fun x => reg_tendsto_out hfc hfs x)).trans
  apply liminf_le_of_frequently_le'
  apply Frequently.of_forall
  intro n
  rw [reg_eq]
  apply eLpNorm_const_smul_le.trans
  have hN : ‖normalizer‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ofReal_le_ofReal norm_normalizer
  calc
    _ ≤ 1 * eLpNorm (conv (fun y => dampingFamily (epsilon n) 1 ‖y‖) f) 4 volume :=
      mul_le_mul_of_nonneg_right hN zero_le
    _ ≤ _ := by
      rw [one_mul]
      have hC : (C : ℝ≥0∞) = enOfReal stripConstant :=
        (ofReal_eq_coe_nnreal stripConstant_nonneg).symm
      rw [hC]
      exact damped_kernel_bound _ (by unfold epsilon; positivity) hfc hfs
