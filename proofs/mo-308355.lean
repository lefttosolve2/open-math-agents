import OMAStatements.S_mo_308355

open MeasureTheory Set Real FourierTransform OMA.S_mo_308355

namespace OMA.P_mo_308355

lemma exp_integrable (u : ℝ → ℝ) :
    IntegrableOn u (Ioi 0) ↔ Integrable (fun t => exp t * u (exp t)) := by
  simpa [image_univ, range_exp, abs_of_pos (exp_pos _), smul_eq_mul] using
    integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := univ) MeasurableSet.univ
      (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn u

lemma weighted_log (w f) (hf : Measurable f) :
    weighted w f ↔ Integrable (fun t => w (exp t) * ‖liftLog f t‖ ^ 2) := by
  rw [weighted, and_iff_right hf, exp_integrable]
  have he : (fun t => exp t * (w (exp t) * ‖f (exp t)‖ ^ 2)) =
      (fun t => w (exp t) * ‖liftLog f t‖ ^ 2) := by
    funext t
    simp only [liftLog, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt (exp_pos _).le]
    ring
  rw [he]

lemma mellin_iff (f : ℝ → ℂ) (F : H) :
    mellin f F ↔ liftLog f =ᵐ[volume] (𝓕 F : H) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa using hg
  · intro h
    exact ⟨𝓕 F, h, fourierInv_fourier_eq F⟩

lemma domain_iff (f : ℝ → ℂ) (hf : Measurable f) :
    (∃ F, mellin f F) ↔ weighted (fun _ => 1) f := by
  have hl : Measurable (liftLog f) := by unfold liftLog; fun_prop
  rw [weighted_log _ _ hf]
  simp only [one_mul, ← memLp_two_iff_integrable_sq_norm hl.aestronglyMeasurable]
  constructor
  · rintro ⟨F, g, hg, _⟩
    exact (Lp.memLp g).ae_eq hg.symm
  · intro h
    exact ⟨𝓕⁻ (h.toLp _), h.toLp _, h.coeFn_toLp.symm, rfl⟩

lemma sqrt_pos_cast (t : ℝ) : (↑(√(exp t)) : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (sqrt_pos.2 (exp_pos t)).ne'

noncomputable def fromLog (g : ℝ → ℂ) (r : ℝ) : ℂ := (↑(√r) : ℂ)⁻¹ * g (log r)

lemma measurable_fromLog {g : ℝ → ℂ} (hg : Measurable g) : Measurable (fromLog g) := by
  unfold fromLog
  fun_prop

lemma lift_fromLog (g : ℝ → ℂ) : liftLog (fromLog g) = g := by
  funext t
  rw [liftLog, fromLog, log_exp, ← mul_assoc, mul_inv_cancel₀ (sqrt_pos_cast t), one_mul]

lemma moment_of_sum {g : ℝ → ℂ} (hg : Measurable g)
    (h : Integrable (fun t => (1 + exp t) * ‖g t‖ ^ 2)) :
    Integrable (fun t => exp t * ‖g t‖ ^ 2) := by
  apply h.mono_nonneg (by fun_prop)
  · exact Filter.Eventually.of_forall (fun t => by positivity)
  · exact Filter.Eventually.of_forall fun t =>
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

lemma sq_of_sum {g : ℝ → ℂ} (hg : Measurable g)
    (h : Integrable (fun t => (1 + exp t) * ‖g t‖ ^ 2)) :
    Integrable (fun t => ‖g t‖ ^ 2) := by
  apply h.mono_nonneg (by fun_prop)
  · exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  · exact Filter.Eventually.of_forall fun t => by
      simpa using mul_le_mul_of_nonneg_right
        (show 1 ≤ 1 + exp t by linarith [exp_pos t]) (sq_nonneg ‖g t‖)

lemma kernel_change (f : ℝ → ℂ) (s t : ℝ) :
    exp t • kernel f s (exp t) = Complex.exp ((t : ℂ) * s * Complex.I) * liftLog f t := by
  have hs : (↑(√(exp t)) : ℂ) = Complex.exp ((t : ℂ) * (1 / 2)) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (exp_pos _), log_exp, Complex.ofReal_exp]
    push_cast
    rfl
  rw [kernel, liftLog, hs, Complex.real_smul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos t).ne'),
    ← Complex.ofReal_log (exp_pos t).le, log_exp, Complex.ofReal_exp, ← mul_assoc, ← mul_assoc,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  ring

lemma schwartz_integral {f : ℝ → ℂ} {g : SchwartzMap ℝ ℂ}
    (hg : liftLog f = (g : ℝ → ℂ)) (ξ : ℝ) :
    (𝓕⁻ g : SchwartzMap ℝ ℂ) ξ = (√(2 * π) : ℂ) * integralM f (2 * π * ξ) := by
  have hc : (↑(√(2 * π)) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity : 0 < √(2 * π)))
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn (kernel f (2 * π * ξ))
  simp only [image_univ, range_exp, abs_of_pos (exp_pos _), Measure.restrict_univ] at hsub
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', integralM, ← mul_assoc,
    mul_inv_cancel₀ hc, one_mul, hsub]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [kernel_change, hg, smul_eq_mul, RCLike.inner_apply]
  push_cast
  congr 2
  simp [mul_comm, mul_left_comm, mul_assoc]

end OMA.P_mo_308355

open OMA.P_mo_308355

theorem OMA.solution : type_of% @OMA.S_mo_308355.main := by
  refine ⟨?_, domain_iff, ?_, ?_, ?_, ?_⟩
  · intro f g hg F
    have ha : liftLog f =ᵐ[volume] (g.toLp 2 : H) := by rw [hg]; exact (g.coeFn_toLp 2).symm
    have hb : ((𝓕⁻ (g.toLp 2) : H) : ℝ → ℂ) =ᵐ[volume]
        fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ) := by
      rw [SchwartzMap.toLp_fourierInv_eq]
      exact (SchwartzMap.coeFn_toLp (𝓕⁻ g) 2).trans (Filter.Eventually.of_forall (schwartz_integral hg))
    constructor
    · rintro ⟨k, hk, rfl⟩
      simpa [Lp.ext (hk.symm.trans ha)] using hb
    · intro h
      exact ⟨g.toLp 2, ha, Lp.ext (hb.trans h.symm)⟩
  · intro f hf
    have hm : Measurable (liftLog f) := by unfold liftLog; have := hf.1; fun_prop
    apply (domain_iff f hf.1).2
    apply (weighted_log _ _ hf.1).2
    simpa using sq_of_sum hm ((weighted_log _ _ hf.1).1 hf)
  · intro F
    let g : H := 𝓕 F
    have hm : Measurable g := (Lp.stronglyMeasurable g).measurable
    constructor
    · rintro ⟨f, hf, hF⟩
      have ha := (mellin_iff f F).1 hF
      have hb := (weighted_log _ _ hf.1).1 hf
      have hi : Integrable (fun t => (1 + exp t) * ‖g t‖ ^ 2) :=
        hb.congr (ha.mono fun t ht => by dsimp; rw [ht])
      exact moment_of_sum hm hi
    · intro h
      refine ⟨fromLog g, (weighted_log _ _ (measurable_fromLog hm)).2 ?_, (mellin_iff _ _).2 ?_⟩
      · rw [lift_fromLog]
        simp only [add_mul, one_mul]
        change Integrable ((fun t : ℝ => ‖g t‖ ^ 2) + fun t : ℝ => exp t * ‖g t‖ ^ 2)
        exact ((Lp.memLp g).integrable_norm_pow two_ne_zero).add h
      · rw [lift_fromLog]
  · let g : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun _ => 1)
    have hm : Measurable g := measurable_const.indicator measurableSet_Ioi
    have hs : (fun t => ‖g t‖ ^ 2) = (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [g, ht]
    refine ⟨fromLog g, (weighted_log _ _ (measurable_fromLog hm)).2 ?_, ?_⟩
    · rw [lift_fromLog]
      simp_rw [show ∀ t, ‖g t‖ ^ 2 = _ from congrFun hs]
      apply ((integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_exp_neg_Ioi 0)).mono_nonneg
      · have hm₁ : Measurable ((Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))) :=
          measurable_const.indicator measurableSet_Ioi
        exact (((measurable_const.add continuous_exp.measurable).inv).mul hm₁).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun t => by
          by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht] <;> positivity
      · exact Filter.Eventually.of_forall fun t => by
          by_cases ht : t ∈ Ioi (0 : ℝ)
          · simpa [ht, exp_neg] using inv_anti₀ (exp_pos t) (by linarith : exp t ≤ 1 + exp t)
          · simp [ht]
    · intro h
      have hi := (weighted_log _ _ (measurable_fromLog hm)).1
        ((domain_iff _ (measurable_fromLog hm)).1 h)
      simp only [lift_fromLog, one_mul, hs, integrable_indicator_iff measurableSet_Ioi,
        IntegrableOn, integrable_const_iff, isFiniteMeasure_iff, Measure.restrict_apply_univ,
        Real.volume_Ioi, lt_irrefl, one_ne_zero, or_self] at hi
  · intro F
    let g : H := 𝓕 F
    have hm : Measurable g := (Lp.stronglyMeasurable g).measurable
    refine ⟨fromLog g, (weighted_log _ _ (measurable_fromLog hm)).2 ?_, (mellin_iff _ _).2 ?_⟩
    · rw [lift_fromLog]
      apply ((Lp.memLp g).integrable_norm_pow two_ne_zero).mono_nonneg (by fun_prop)
      · exact Filter.Eventually.of_forall (fun t => by positivity)
      · exact Filter.Eventually.of_forall fun t => by
          simpa using mul_le_mul_of_nonneg_right
            (inv_anti₀ (show (0 : ℝ) < 1 by norm_num) (show 1 ≤ 1 + exp t by linarith [exp_pos t]))
            (sq_nonneg ‖g t‖)
    · rw [lift_fromLog]
