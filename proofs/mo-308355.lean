import OMAStatements.S_mo_308355
import Mathlib

-- Problem: mo-308355
-- Upstream: https://mathoverflow.net/questions/308355
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory Set Real FourierTransform
noncomputable section


namespace OMA.Aux_mo_308355

open OMA.S_mo_308355

private theorem weighted_log {w : ℝ → ℝ} {f : ℝ → ℂ} (hf : Measurable f) :
    weighted w f ↔ Integrable (fun t => w (exp t) * ‖liftLog f t‖ ^ 2) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn (fun r => w r * ‖f r‖ ^ 2)
  rw [image_univ, Real.range_exp, integrableOn_univ] at h
  have he : (fun t => |exp t| • (w (exp t) * ‖f (exp t)‖ ^ 2)) =
      (fun t => w (exp t) * ‖liftLog f t‖ ^ 2) := by
    funext t
    rw [liftLog, norm_mul, Complex.norm_of_nonneg (sqrt_nonneg _),
      mul_pow, sq_sqrt (exp_pos _).le, abs_of_pos (exp_pos _), smul_eq_mul]
    ring_nf
  simpa only [weighted, hf, true_and, he] using h

private theorem log_measurable {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (liftLog f) :=
  (Complex.continuous_ofReal.measurable.comp
    (continuous_sqrt.measurable.comp continuous_exp.measurable)).mul (hf.comp continuous_exp.measurable)

private noncomputable def unlift (g : ℝ → ℂ) (r : ℝ) : ℂ := (√r : ℂ)⁻¹ * g (log r)

private theorem measurable_unlift {g : ℝ → ℂ} (hg : Measurable g) :
    Measurable (unlift g) :=
  (Complex.continuous_ofReal.measurable.comp continuous_sqrt.measurable).inv.mul (hg.comp measurable_log)

private theorem lift_unlift (g : ℝ → ℂ) : liftLog (unlift g) = g := by
  funext t
  have h : (√(exp t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt_pos.2 (exp_pos t)))
  simp [liftLog, unlift, log_exp, h]

private theorem mellin_iff (f : ℝ → ℂ) (F : H) :
    OMA.S_mo_308355.mellin f F ↔ liftLog f =ᵐ[volume] (𝓕 F : H) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    rwa [fourier_fourierInv_eq]
  · intro h
    exact ⟨𝓕 F, h, fourierInv_fourier_eq F⟩

private theorem domain_iff (f : ℝ → ℂ) :
    (∃ F, OMA.S_mo_308355.mellin f F) ↔ MemLp (liftLog f) 2 volume := by
  constructor
  · rintro ⟨F, g, hg, _⟩
    exact (memLp_congr_ae hg).2 (Lp.memLp g)
  · intro h
    exact ⟨𝓕⁻ (h.toLp _), h.toLp _, h.coeFn_toLp.symm, rfl⟩

private theorem unweighted_iff {f : ℝ → ℂ} (hf : Measurable f) :
    (∃ F, OMA.S_mo_308355.mellin f F) ↔ weighted (fun _ => 1) f := by
  rw [domain_iff, memLp_two_iff_integrable_sq_norm (log_measurable hf).aestronglyMeasurable,
    weighted_log hf]
  simp

private theorem square_integrable (g : H) : Integrable (fun t => ‖g t‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)

private theorem weighted_ae {w : ℝ → ℝ} {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) :
    (fun t => w t * ‖f t‖ ^ 2) =ᵐ[volume] (fun t => w t * ‖g t‖ ^ 2) := by
  filter_upwards [h] with t ht
  rw [ht]

private theorem positive_weight_iff {g : ℝ → ℂ} (hg : Integrable (fun t => ‖g t‖ ^ 2)) :
    Integrable (fun t => (1 + exp t) * ‖g t‖ ^ 2) ↔
      Integrable (fun t => exp t * ‖g t‖ ^ 2) := by
  have he : (fun t => (1 + exp t) * ‖g t‖ ^ 2) =
      (fun t => ‖g t‖ ^ 2) + (fun t => exp t * ‖g t‖ ^ 2) := by
    funext t
    simp [add_mul]
  rw [he]
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using h.sub hg
  · exact hg.add

private theorem weight_mono {f : ℝ → ℂ} {v w : ℝ → ℝ} (hv : Measurable v)
    (hv0 : ∀ t, 0 ≤ v t) (hvw : ∀ t, v t ≤ w t) (hf : Measurable f)
    (h : Integrable (fun t => w t * ‖f t‖ ^ 2)) :
    Integrable (fun t => v t * ‖f t‖ ^ 2) := by
  refine h.mono' (show AEStronglyMeasurable (fun t => v t * ‖f t‖ ^ 2) volume by
    exact (hv.mul (hf.norm.pow_const 2)).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hv0 t) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hvw t) (sq_nonneg _)

private theorem integral_fourier (f : ℝ → ℂ) (ξ : ℝ) :
    (√(2 * π) : ℂ) * integralM f (2 * π * ξ) = 𝓕⁻ (liftLog f) ξ := by
  have hc : (√(2 * π) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt_pos.2 (mul_pos two_pos pi_pos)))
  let s : ℂ := (1 : ℂ) / 2 + Complex.I * ((2 * π * ξ : ℝ) : ℂ)
  have hs : s.re = 1 / 2 := by simp [s, Complex.mul_re]
  have hi : s.im / (2 * π) = ξ := by
    simp [s, Complex.mul_im, mul_div_cancel_left₀, pi_ne_zero]
  have hk : ∫ r in Ioi (0 : ℝ), kernel f (2 * π * ξ) r = _root_.mellin f s := by
    unfold _root_.mellin kernel
    congr 1
    ext r
    rw [smul_eq_mul]
    congr 2
    dsimp [s]
    ring_nf
  have hfun : (fun u : ℝ => exp (-s.re * u) • f (exp (-u))) =
      fun u => liftLog f (-u) := by
    funext u
    rw [hs, liftLog, sqrt_eq_rpow, ← Real.exp_mul, Complex.real_smul]
    congr 2
    ring_nf
  rw [integralM, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, hk, mellin_eq_fourier,
    hi, hfun, fourierInv_eq_fourier_comp_neg]

private theorem schwartz_graph (f : ℝ → ℂ) (g : SchwartzMap ℝ ℂ)
    (h : liftLog f = (g : ℝ → ℂ)) (F : H) :
    OMA.S_mo_308355.mellin f F ↔ (F : ℝ → ℂ) =ᵐ[volume]
      (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) := by
  have hg : OMA.S_mo_308355.mellin f ((𝓕⁻ g).toLp 2) := by
    refine ⟨g.toLp 2, ?_, g.toLp_fourierInv_eq⟩
    rw [h]
    exact (g.coeFn_toLp 2).symm
  have hcoe : (((𝓕⁻ g).toLp 2 : H) : ℝ → ℂ) =ᵐ[volume]
      (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) := by
    refine ((𝓕⁻ g).coeFn_toLp 2).trans (Filter.Eventually.of_forall fun ξ => ?_)
    rw [integral_fourier, h]
    exact congrFun (SchwartzMap.fourierInv_coe g) ξ
  constructor
  · intro hF
    have he : (𝓕 F : H) = 𝓕 ((𝓕⁻ g).toLp 2 : H) :=
      Lp.ext (((mellin_iff f F).1 hF).symm.trans ((mellin_iff f _).1 hg))
    have hF' := congrArg (fun x : H => (𝓕⁻ x : H)) he
    rw [fourierInv_fourier_eq, fourierInv_fourier_eq] at hF'
    rwa [hF']
  · intro hF
    rwa [Lp.ext (hF.trans hcoe.symm)]

private theorem positive_domain {f : ℝ → ℂ} (h : weighted (fun r => 1 + r) f) :
    ∃ F, OMA.S_mo_308355.mellin f F := by
  apply (unweighted_iff h.1).2
  apply (weighted_log h.1).2
  exact weight_mono measurable_const (fun _ => zero_le_one)
    (fun t => le_add_of_nonneg_right (exp_pos t).le)
    (log_measurable h.1) ((weighted_log h.1).1 h)

private theorem measurable_preimage (F : H) :
    ∃ f, Measurable f ∧ OMA.S_mo_308355.mellin f F := by
  let g : H := 𝓕 F
  have hg := Lp.aestronglyMeasurable g
  refine ⟨unlift (hg.mk g), measurable_unlift hg.measurable_mk, (mellin_iff _ _).2 ?_⟩
  rw [lift_unlift]
  exact hg.ae_eq_mk.symm

private theorem positive_image (F : H) :
    (∃ f, weighted (fun r => 1 + r) f ∧ OMA.S_mo_308355.mellin f F) ↔
      Integrable (fun t : ℝ => exp t * ‖(𝓕 F : H) t‖ ^ 2) := by
  have hw := positive_weight_iff (square_integrable (𝓕 F))
  constructor
  · rintro ⟨f, hf, hm⟩
    exact hw.1 (((weighted_log hf.1).1 hf).congr (weighted_ae ((mellin_iff _ _).1 hm)))
  · intro h
    obtain ⟨f, hf, hm⟩ := measurable_preimage F
    exact ⟨f, (weighted_log hf).2 ((hw.2 h).congr
      (weighted_ae ((mellin_iff _ _).1 hm).symm)), hm⟩

private theorem reciprocal_image (F : H) :
    ∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ OMA.S_mo_308355.mellin f F := by
  obtain ⟨f, hf, hm⟩ := measurable_preimage F
  refine ⟨f, (weighted_log hf).2 ?_, hm⟩
  apply weight_mono (w := fun _ => 1)
    (measurable_const.add continuous_exp.measurable).inv
    (fun t => inv_nonneg.mpr (add_nonneg zero_le_one (exp_pos t).le))
    (fun t => inv_le_one_of_one_le₀ (le_add_of_nonneg_right (exp_pos t).le))
    (log_measurable hf)
  have he := weighted_ae (w := fun _ => 1) ((mellin_iff _ _).1 hm).symm
  simp only [one_mul] at he ⊢
  exact (square_integrable (𝓕 F)).congr he

private theorem reciprocal_counterexample :
    ∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ ¬ ∃ F, OMA.S_mo_308355.mellin f F := by
  let g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hf := measurable_unlift hg
  refine ⟨unlift g, (weighted_log hf).2 ?_, ?_⟩
  · rw [lift_unlift]
    have h := (integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi
    refine h.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact ((measurable_const.add continuous_exp.measurable).inv.mul
        (hg.norm.pow_const 2)).aestronglyMeasurable
    · by_cases ht : t ∈ Ioi (0 : ℝ)
      · have hp : 0 < 1 + exp t := by positivity
        have hle : (1 + exp t)⁻¹ ≤ exp (-t) := by
          rw [exp_neg]
          exact inv_anti₀ (exp_pos t) (le_add_of_nonneg_left zero_le_one)
        simpa [g, ht, Real.norm_eq_abs, abs_of_pos hp] using hle
      · simp [g, ht]
  · rw [domain_iff, lift_unlift, memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
    intro h
    have he : (fun t => ‖g t‖ ^ 2) = (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [g, ht]
    rw [he, integrable_indicator_iff measurableSet_Ioi, integrableOn_const_iff, Real.volume_Ioi] at h
    simp at h

end OMA.Aux_mo_308355

theorem OMA.solution : type_of% @OMA.S_mo_308355.main := by
  open OMA.Aux_mo_308355 in
  exact ⟨schwartz_graph, fun _ hf => unweighted_iff hf, fun _ hf => positive_domain hf,
    positive_image, reciprocal_counterexample, reciprocal_image⟩
