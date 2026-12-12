import OMAStatements.S_mo_378937
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_378937 Set Filter MeasureTheory Complex
open scoped ContDiff Topology Real ComplexConjugate

-- Polar calculation through lemma cauchy by @siddsg7, reused from our MO 500549.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/266874
namespace BS378937
private noncomputable def phase (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I

private lemma unit_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase, Complex.norm_cos_add_sin_mul_I]

private lemma phase_cont : Continuous phase := by unfold phase; fun_prop

private lemma phase_deriv (θ : ℝ) : HasDerivAt phase (I * phase θ) θ := by
  convert! (Real.hasDerivAt_cos θ).ofReal_comp.fun_add
    ((Real.hasDerivAt_sin θ).ofReal_comp.mul_const I) using 1
  simp only [phase, ofReal_neg]
  linear_combination (Real.sin θ : ℂ) * I_sq

private noncomputable def point (p : ℝ × ℝ) := (p.1 : ℂ) * phase p.2
private noncomputable def rad (F : ℂ → ℂ) (p : ℝ × ℝ) :=
  fderiv ℝ F (point p) (phase p.2)
private noncomputable def ang (F : ℂ → ℂ) (p : ℝ × ℝ) :=
  fderiv ℝ F (point p) (I * phase p.2)

private lemma rotate (L : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    L (phase θ) + I * L (I * phase θ) =
    ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I) * (L 1 + I * L I) := by
  have e : phase θ = Real.cos θ • (1 : ℂ) + Real.sin θ • I := by simp [phase, real_smul]
  have ie : I * phase θ = -Real.sin θ • (1 : ℂ) + Real.cos θ • I := by
    simp only [phase, real_smul, ofReal_neg]
    linear_combination (Real.sin θ : ℂ) * I_sq
  rw [ie, e, map_add, map_add]
  simp only [map_smul]
  simp only [real_smul, ofReal_neg]
  linear_combination (Real.sin θ : ℂ) * L I * Complex.I_sq

-- The radial Jacobian cancels the Cauchy singularity. The angular
-- part integrates to zero and the radial part gives the center value.
private lemma polar_identity (F : ℂ → ℂ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    p.1 • scalar F (Complex.polarCoord.symm p) =
    (rad F p + I * ang F p) / 2 := by
  have he : Complex.polarCoord.symm p = point p := by rw [Complex.polarCoord_symm_apply]; rfl
  rw [he, real_smul]
  unfold rad ang scalar barD
  rw [rotate]
  have hu : phase p.2 * ((Real.cos p.2 : ℂ) - (Real.sin p.2 : ℂ) * I) = 1 := by
    rw [phase, ← sq_sub_sq, mul_pow, I_sq]
    rw [mul_neg_one, sub_neg_eq_add]
    exact_mod_cast Real.cos_sq_add_sin_sq p.2
  have hn : phase p.2 ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have hr : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  generalize fderiv ℝ F (point p) = L
  unfold point
  field_simp
  linear_combination -(L 1 + I * L I) * hu

private lemma cont_parts {F : ℂ → ℂ} (h : Test F) :
    Continuous (rad F) ∧ Continuous (ang F) := by
  have hp : Continuous point := by
    unfold point
    exact (continuous_ofReal.comp continuous_fst).mul (phase_cont.comp continuous_snd)
  have hd := (h.1.continuous_fderiv (by simp)).comp hp
  exact ⟨hd.clm_apply (phase_cont.comp continuous_snd),
    hd.clm_apply (continuous_const.mul (phase_cont.comp continuous_snd))⟩

private lemma angle_integral {F : ℂ → ℂ} (h : Test F) (r : ℝ) (hr : 0 < r) :
    (∫ θ in Ioo (-π) π, ang F (r, θ)) = 0 := by
  have hc : Continuous (fun θ => ang F (r, θ)) :=
    (cont_parts h).2.comp (continuous_const.prodMk continuous_id)
  have hf : ∀ θ, HasDerivAt (fun t => F (point (r, t))) (r • ang F (r, θ)) θ := by
    intro θ
    have hz : HasDerivAt (fun t => point (r, t)) (r • (I * phase θ)) θ := by
      rw [real_smul]
      exact (phase_deriv θ).const_mul (r : ℂ)
    have hd := (h.1.differentiable (by simp) (point (r, θ))).hasFDerivAt
    simpa only [Function.comp_def, ang, map_smul] using hd.comp_hasDerivAt θ hz
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (f' := fun θ => r • ang F (r, θ)) (fun θ _ => hf θ)
    ((show Continuous (fun θ => r • ang F (r, θ)) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, integral_smul] at hi
  have he : point (r, π) = point (r, -π) := by simp [point, phase]
  rw [he, sub_self] at hi
  exact (smul_eq_zero.mp hi).resolve_left hr.ne'

private lemma radial_integral {F : ℂ → ℂ} (h : Test F) {R : ℝ} (hR : 0 < R)
    (hout : ∀ z : ℂ, R ≤ ‖z‖ → F z = 0) (θ : ℝ) :
    (∫ r in Ioc 0 R, rad F (r, θ)) = -F 0 := by
  have hc : Continuous (fun r => rad F (r, θ)) :=
    (cont_parts h).1.comp (continuous_id.prodMk continuous_const)
  have hf : ∀ r, HasDerivAt (fun t => F (point (t, θ))) (rad F (r, θ)) r := by
    intro r
    have hz : HasDerivAt (fun t => point (t, θ)) (phase θ) r := by
      simpa [point] using ((hasDerivAt_id' r).ofReal_comp.mul_const (phase θ))
    exact (h.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hz
  rw [← intervalIntegral.integral_of_le hR.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => F (point (t, θ)))
    (fun r _ => hf r) (hc.intervalIntegrable _ _)]
  rw [hout _ (by simp [point, unit_phase, abs_of_pos hR])]
  simp [point]

private lemma rectangle {F : ℂ → ℂ} (h : Test F) {R : ℝ} (hR : 0 < R)
    (hout : ∀ z : ℂ, R ≤ ‖z‖ → F z = 0) :
    (∫ p in Ioc 0 R ×ˢ Ioo (-π) π, (rad F p + I * ang F p) / 2) =
      -(π : ℂ) * F 0 := by
  let s := Ioc 0 R
  let t := Ioo (-π) π
  let μ := (volume.restrict s).prod (volume.restrict t)
  have hint (f : ℝ × ℝ → ℂ) (hc : Continuous f) : Integrable f μ := by
    unfold μ
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have ha : IntegrableOn f (Icc 0 R ×ˢ Icc (-π) π) :=
      hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact ha.mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hr := hint _ (cont_parts h).1
  have ha := hint _ (cont_parts h).2
  have hrad : (∫ p, rad F p ∂μ) = -2 * (π : ℂ) * F 0 := by
    rw [integral_prod_symm _ hr]
    simp only [s, t, radial_integral h hR hout]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), real_smul]
    push_cast
    ring
  have hang : (∫ p, ang F p ∂μ) = 0 := by
    rw [integral_prod _ ha]
    trans ∫ _r in s, (0 : ℂ)
    · exact setIntegral_congr_fun measurableSet_Ioc
        (fun r hr' => angle_integral h r hr'.1)
    · simp
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_div,
    integral_add hr (ha.const_mul I), integral_const_mul, hang, hrad]
  ring

private lemma cauchy {F : ℂ → ℂ} (h : Test F) :
    -(π : ℂ)⁻¹ * (∫ w, scalar F w) = F 0 := by
  obtain ⟨R, hR, hsub⟩ := (show IsCompact (tsupport F) from h.2).isBounded.exists_pos_norm_lt
  have hout (z : ℂ) (hz : R ≤ ‖z‖) : z ∉ tsupport F := fun hm => not_lt.mpr hz (hsub z hm)
  have hF (z : ℂ) (hz : R ≤ ‖z‖) : F z = 0 :=
    not_ne_iff.mp (fun hne => hout z hz (subset_tsupport F hne))
  have hD (z : ℂ) (hz : R ≤ ‖z‖) : fderiv ℝ F z = 0 :=
    not_ne_iff.mp (fun hne => hout z hz (support_fderiv_subset ℝ hne))
  have he : (∫ w, scalar F w) = -(π : ℂ) * F 0 := by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    trans ∫ p in Ioi 0 ×ˢ Ioo (-π) π, (rad F p + I * ang F p) / 2
    · exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
        (fun p hp => polar_identity F p hp.1)
    rw [← rectangle h hR hF]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioc_subset_Ioi_self (Subset.refl _))
    intro p hp
    have hr : R ≤ p.1 :=
      le_of_not_ge (fun ha => hp.2 ⟨⟨hp.1.1, ha⟩, hp.1.2⟩)
    have hz : R ≤ ‖point p‖ := by simpa [point, unit_phase, abs_of_pos (hR.trans_le hr)] using hr
    simp [rad, ang, hD _ hz]
  rw [he]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private lemma translated {F : ℂ → ℂ} (h : Test F) (y : ℂ) :
    (∫ x, barD F x / (x-y)) = -(π : ℂ) * F y := by
  let G := fun z => F (z+y)
  have hg : Test G := ⟨h.1.comp (contDiff_id.add contDiff_const),
    h.2.comp_homeomorph (Homeomorph.addRight y)⟩
  have hg' (z : ℂ) : fderiv ℝ G z = fderiv ℝ F (z+y) := by
    have hf := (h.1.differentiable (by simp) (z+y)).hasFDerivAt
    exact (hf.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const y)).fderiv
  rw [← integral_add_right_eq_self (fun x => barD F x / (x-y)) y]
  trans ∫ z, scalar G z
  · apply integral_congr_ae
    filter_upwards with z
    simp [scalar,barD,hg']
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc := cauchy hg
  rw [show G 0 = F y by simp [G]] at hc
  rw [← hc]
  field_simp

private lemma uniform {p q a b : ℝ} (pa : p.HolderConjugate a) (qb : q.HolderConjugate b)
    (ha : 2 < a) (hb : b < 2) {f : ℂ → ℝ} (hf : Measurable f)
    (hp : Integrable (fun y => ‖f y‖ ^ p)) (hq : Integrable (fun y => ‖f y‖ ^ q)) :
    ∃ C : ℝ, ∀ x, Integrable (density f x) ∧ (∫ y, ‖density f x y‖) ≤ C := by
  have hp0 := pa.left_pos
  have ha0 := pa.right_pos
  have hq0 := qb.left_pos
  have hb0 := qb.right_pos
  let L := fun y => ‖f y‖ ^ p / p + ‖f y‖ ^ q / q
  have hl : Integrable L := (hp.div_const p).add (hq.div_const q)
  let N := (Metric.ball (0:ℂ) 1).indicator (fun z => ‖z‖ ^ (-b))
  have hn : Integrable N := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := b) (by norm_num) (by simpa using hb)
    · filter_upwards with z
      simp [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) (-b))]
    · exact (by fun_prop : Measurable (fun z : ℂ => ‖z‖ ^ (-b))).aestronglyMeasurable
  let T := fun z : ℂ => (2:ℝ)^a * (1 + ‖z‖) ^ (-a)
  have ht : Integrable T :=
    (integrable_one_add_norm (E := ℂ) (μ := volume) (r := a) (by simpa using ha)).const_mul _
  let K := fun z => T z / a + N z / b
  have hk : Integrable K := (ht.div_const a).add (hn.div_const b)
  have hk0 (z : ℂ) : 0 ≤ N z := by
    apply indicator_nonneg
    intro x _
    positivity
  have bound (x y : ℂ) : ‖density f x y‖ ≤ L y + K (x-y) := by
    rw [density, norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_real, div_eq_mul_inv]
    generalize x-y = z
    unfold L K
    have ht0 : 0 ≤ T z := by unfold T; positivity
    by_cases hz : ‖z‖ < 1
    · have e := Real.young_inequality_of_nonneg (norm_nonneg (f y))
        (inv_nonneg.mpr (norm_nonneg z)) qb
      rw [Real.inv_rpow (norm_nonneg z), ← Real.rpow_neg (norm_nonneg z)] at e
      rw [show N z = ‖z‖ ^ (-b) from indicator_of_mem (by simpa using hz : z ∈ Metric.ball (0:ℂ) 1) _]
      linarith [show 0 ≤ ‖f y‖ ^ p / p by positivity, div_nonneg ht0 ha0.le]
    · have e := Real.young_inequality_of_nonneg (norm_nonneg (f y))
        (inv_nonneg.mpr (norm_nonneg z)) pa
      rw [Real.inv_rpow (norm_nonneg z), ← Real.rpow_neg (norm_nonneg z)] at e
      have hzt : ‖z‖ ^ (-a) ≤ T z := by
        have hu : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
        have he := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖z‖) hu (neg_nonpos.mpr ha0.le)
        rw [Real.mul_rpow (by norm_num) (norm_nonneg z), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at he
        exact (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^a)).mp he
      linarith [div_le_div_of_nonneg_right hzt ha0.le, div_nonneg (hk0 z) hb0.le,
        show 0 ≤ ‖f y‖ ^ q / q by positivity]
  refine ⟨(∫ y, L y) + ∫ z, K z, fun x => ?_⟩
  have hm := hl.add (hk.comp_sub_left x)
  have hi : Integrable (density f x) :=
    hm.mono' (by unfold density; apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall (bound x))
  refine ⟨hi,?_⟩
  have h := integral_mono hi.norm hm (bound x)
  simp only [Pi.add_apply] at h
  rwa [integral_add hl (hk.comp_sub_left x),integral_sub_left_eq_self] at h

end BS378937
open BS378937

theorem OMA.solution : type_of% @OMA.S_mo_378937.main := by
  intro p q a b pa qb ha hb f hf hp hq
  have hu := uniform pa qb ha hb hf hp hq
  refine ⟨hu,?_⟩
  obtain ⟨C,hC⟩ := hu
  intro F hF
  let D := fun x => 2 * barD F x
  have hd := hF.1.continuous_fderiv (by simp)
  have hc : Continuous D := by unfold D barD; fun_prop
  have hs : HasCompactSupport D := by
    apply hF.2.mono'
    intro w hw
    apply support_fderiv_subset ℝ
    intro he
    apply hw
    simp [D,barD,he]
  let B := fun x y => density f x y * D x
  have hm : AEStronglyMeasurable (Function.uncurry B) (volume.prod volume) := by
    unfold Function.uncurry B density
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hi : Integrable (Function.uncurry B) (volume.prod volume) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨Eventually.of_forall (fun x => (hC x).1.mul_const (D x)), ?_⟩
    apply ((hc.integrable_of_hasCompactSupport hs).norm.const_mul C).mono'
      hm.norm.integral_prod_right'
    filter_upwards with x
    change ‖∫ y, ‖density f x y * D x‖‖ ≤ C * ‖D x‖
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [norm_mul]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hC x).2 (norm_nonneg _)
  have hw (x : ℂ) : conj (velocity f x) * (2 * barD F x) = ∫ y, B x y := by
    simp [velocity,B,D,integral_mul_const]
  simp_rw [hw]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have he (x : ℂ) : B x y = (-2 * I * f y) * (barD F x / (x-y)) := by
    unfold B D density
    ring
  simp_rw [he]
  rw [integral_const_mul, translated hF]
  ring

