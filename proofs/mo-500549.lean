import OMAStatements.S_mo_500549
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_500549 Set Filter MeasureTheory Complex
open scoped ContDiff Topology Real

namespace HS500549

private lemma scalar_int {F : ℂ → ℂ} (h : Test F) : Integrable (scalar F) := by
  have hi : LocallyIntegrable (fun w : ℂ => w⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by norm_num)
    · norm_num
    · filter_upwards with w
      simp [Real.rpow_neg_one]
    · exact measurable_id.inv.aestronglyMeasurable
  have hd := h.1.continuous_fderiv (by simp)
  have hc : Continuous (barD F) := by
    unfold barD
    fun_prop
  have hs : HasCompactSupport (barD F) := by
    apply h.2.mono'
    intro w hw
    apply support_fderiv_subset ℝ
    intro he
    apply hw
    simp [barD, he]
  unfold scalar
  simpa [div_eq_mul_inv] using hi.integrable_smul_left_of_hasCompactSupport hc hs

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

-- Vanishing near the spectrum leaves the operator calculus unchanged.
private lemma bump {α : ℂ} {S : Set ℂ} (hs : IsClosed S) (hα : α ∉ S) :
    ∃ F : ℂ → ℂ, Test F ∧ F 0 = 1 ∧ ∀ z ∈ S, z - α ∉ tsupport F := by
  let U := (fun w : ℂ => w + α) ⁻¹' Sᶜ
  have hu : U ∈ 𝓝 0 := (hs.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds
    (by simpa using hα)
  obtain ⟨f, hf, hc, hd, _, h0⟩ := exists_contDiff_tsupport_subset (n := ⊤) hu
  let F : ℂ → ℂ := fun z => (f z : ℂ)
  have he : tsupport F = tsupport f := by
    unfold tsupport
    have he' : Function.support F = Function.support f := by
      ext z
      simp [Function.mem_support, F]
    rw [he']
  have hg : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hd
  refine ⟨F, ⟨hg, ?_⟩, by simp [F, h0], ?_⟩
  · show IsCompact (tsupport F)
    rw [he]
    exact hc
  · intro z hz ha
    rw [he] at ha
    have hb : z - α + α ∉ S := hf ha
    exact hb (by simpa using hz)

end HS500549

open HS500549

theorem OMA.solution : type_of% @OMA.S_mo_500549.main := by
  refine ⟨fun F h => ⟨scalar_int h, cauchy h⟩, ?_⟩
  intro E _ _ A L α φ hL hφ
  have paired (F : ℂ → ℂ) (u : ℂ → E) (y : E) (hf : Test F)
      (hu : ∀ᵐ w, (α + w) • u w - A (u w) = barD F w • φ) :
      Integrable (fun w => L (u w)) ∧
      (L y = -(π : ℂ)⁻¹ * (∫ w, L (u w)) ↔ L y = F 0 * L φ) := by
    have he : (fun w => L (u w)) =ᵐ[volume] (fun w => scalar F w * L φ) := by
      filter_upwards [hu, volume.ae_ne (0 : ℂ)] with w hw hw'
      have ha := congrArg L hw
      rw [map_sub, map_smul, map_smul, hL, smul_eq_mul, smul_eq_mul] at ha
      unfold scalar
      field_simp
      linear_combination ha
    refine ⟨((scalar_int hf).mul_const (L φ)).congr he.symm, ?_⟩
    rw [integral_congr_ae he, integral_mul_const, ← mul_assoc, cauchy hf]
  refine ⟨?_, paired, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    apply hφ
    rw [← hu, map_sub, map_smul, hL, smul_eq_mul, sub_self]
  · intro B _ _ _ j F v hf hc hv hu
    let K : B →L[ℂ] ℂ := ⟨L.comp j, hc⟩
    apply (paired F (fun w => j (v w)) _ hf hu).2.mp
    change K (-(π : ℂ)⁻¹ • ∫ w, v w) = -(π : ℂ)⁻¹ * ∫ w, K (v w)
    rw [map_smul, smul_eq_mul, K.integral_comp_comm hv]
  · intro S hs hα
    obtain ⟨F, hf, h0, hvan⟩ := bump hs hα
    refine ⟨F, hf, h0, hvan, ?_⟩
    rw [integral_mul_const, ← mul_assoc, cauchy hf, h0, one_mul, map_zero]
    exact hφ
