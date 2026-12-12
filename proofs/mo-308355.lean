import OMAStatements.S_mo_308355

/- Crux: ∀ (f : ℝ → ℂ) (ξ : ℝ),
    𝓕⁻ (OMA.S_mo_308355.liftLog f) ξ =
      (√(2 * π) : ℂ) * OMA.S_mo_308355.integralM f (2 * π * ξ).
   The substitution r = exp t transfers the Mellin kernel to the inverse
   Fourier kernel, including the square-root factor and the sign. -/

open MeasureTheory Set Real FourierTransform
open scoped ENNReal
noncomputable section

namespace OMA.S_mo_308355

private theorem exp_image_univ : exp '' (univ : Set ℝ) = Ioi 0 := by
  rw [Set.image_univ, Real.range_exp]

private theorem sqrt_exp_half (t : ℝ) : √(exp t) = exp (t / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  congr 1
  ring

private theorem mellin_kernel_subst (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕⁻ (liftLog f) ξ = (√(2 * π) : ℂ) * integralM f (2 * π * ξ) := by
  have hnorm : (√(2 * π) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  rw [integralM, ← mul_assoc, mul_inv_cancel₀ hnorm, one_mul, ← exp_image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [] with t
  rw [liftLog, kernel, abs_of_pos (exp_pos t), sqrt_exp_half,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos t).ne'),
    ← Complex.ofReal_log (exp_pos t).le, Real.log_exp]
  simp only [Complex.real_smul, smul_eq_mul, Real.inner_apply, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem mellin_schwartz (f : ℝ → ℂ) (g : SchwartzMap ℝ ℂ)
    (h : liftLog f = (g : ℝ → ℂ)) (F : H) :
    mellin f F ↔ (F : ℝ → ℂ) =ᵐ[volume]
      (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) := by
  have hg : liftLog f =ᵐ[volume] ((g.toLp 2 : H) : ℝ → ℂ) := by
    rw [h]
    exact (g.coeFn_toLp 2).symm
  have hi : ((𝓕⁻ (g.toLp 2) : H) : ℝ → ℂ) =ᵐ[volume]
      (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) := by
    rw [SchwartzMap.toLp_fourierInv_eq]
    refine ((𝓕⁻ g : SchwartzMap ℝ ℂ).coeFn_toLp 2).trans ?_
    rw [SchwartzMap.fourierInv_coe, ← h]
    exact Filter.Eventually.of_forall (mellin_kernel_subst f)
  constructor
  · rintro ⟨k, hk, hF⟩
    have he : k = g.toLp 2 := Lp.ext (hk.symm.trans hg)
    rw [he] at hF
    simpa only [← hF] using hi
  · intro hF
    exact ⟨_, hg, Lp.ext (hi.trans hF.symm)⟩

private theorem norm_liftLog_sq (f : ℝ → ℂ) (t : ℝ) :
    ‖liftLog f t‖ ^ 2 = exp t * ‖f (exp t)‖ ^ 2 := by
  rw [liftLog, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (exp_pos t).le]

private theorem weighted_log (w : ℝ → ℝ) (f : ℝ → ℂ) :
    weighted w f ↔ Measurable f ∧ Integrable (fun t => w (exp t) * ‖liftLog f t‖ ^ 2) := by
  unfold weighted
  refine and_congr_right fun _ => ?_
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r => w r * ‖f r‖ ^ 2)
  simpa only [exp_image_univ, integrableOn_univ, abs_of_pos (exp_pos _),
    smul_eq_mul, norm_liftLog_sq, mul_left_comm] using h

private theorem measurable_liftLog {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (liftLog f) := by
  unfold liftLog
  fun_prop

private theorem mellin_log_ae (f : ℝ → ℂ) (F : H) :
    mellin f F ↔ liftLog f =ᵐ[volume] (𝓕 F : H) := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa using hg
  · intro h
    exact ⟨𝓕 F, h, fourierInv_fourier_eq F⟩

private theorem exists_mellin_iff (f : ℝ → ℂ) :
    (∃ F, mellin f F) ↔ MemLp (liftLog f) 2 volume := by
  constructor
  · rintro ⟨F, g, hg, _⟩
    exact (memLp_congr_ae hg).2 (Lp.memLp g)
  · intro h
    exact ⟨𝓕⁻ (h.toLp _), h.toLp _, h.coeFn_toLp.symm, rfl⟩

private theorem mellin_unweighted (f : ℝ → ℂ) (hf : Measurable f) :
    (∃ F, mellin f F) ↔ weighted (fun _ => 1) f := by
  rw [exists_mellin_iff, weighted_log, and_iff_right hf]
  simpa only [one_mul, ENNReal.toReal_ofNat, Real.rpow_two] using
    (integrable_norm_rpow_iff (p := 2) (measurable_liftLog hf).aestronglyMeasurable
      (by norm_num) (by simp)).symm

private theorem mellin_plus_exists (f : ℝ → ℂ) (hf : weighted (fun r => 1 + r) f) :
    ∃ F, mellin f F := by
  rcases (weighted_log _ _).1 hf with ⟨hm, hi⟩
  apply (mellin_unweighted f hm).2
  refine (weighted_log _ _).2 ⟨hm, ?_⟩
  simp only [one_mul]
  refine hi.mono' ((measurable_liftLog hm).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [add_mul, one_mul]
  exact le_add_of_nonneg_right (by positivity)

private def fromLog (g : ℝ → ℂ) (r : ℝ) : ℂ := (√r : ℂ)⁻¹ * g (log r)

private theorem measurable_fromLog {g : ℝ → ℂ} (hg : Measurable g) :
    Measurable (fromLog g) := by
  unfold fromLog
  fun_prop

private theorem liftLog_fromLog (g : ℝ → ℂ) : liftLog (fromLog g) = g := by
  funext t
  have h : (√(exp t) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  rw [liftLog, fromLog, log_exp, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

private theorem mellin_representative (F : H) : ∃ f, Measurable f ∧ mellin f F := by
  let G : H := 𝓕 F
  refine ⟨fromLog G, measurable_fromLog (Lp.stronglyMeasurable G).measurable,
    (mellin_log_ae _ _).2 ?_⟩
  rw [liftLog_fromLog]

private theorem weighted_ae_integrable (w : ℝ → ℝ) {f : ℝ → ℂ} {F : H}
    (h : mellin f F) :
    Integrable (fun t => w (exp t) * ‖liftLog f t‖ ^ 2) ↔
      Integrable (fun t => w (exp t) * ‖(𝓕 F : H) t‖ ^ 2) := by
  apply integrable_congr
  filter_upwards [(mellin_log_ae _ _).1 h] with t ht
  rw [ht]

private theorem mellin_plus_range (F : H) :
    (∃ f, weighted (fun r => 1 + r) f ∧ mellin f F) ↔
      Integrable (fun t : ℝ => exp t * ‖(𝓕 F : H) t‖ ^ 2) := by
  constructor
  · rintro ⟨f, hw, h⟩
    have hi := (weighted_ae_integrable (fun r => 1 + r) h).1 ((weighted_log _ _).1 hw).2
    refine hi.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · exact measurable_exp.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 F : H)).norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      simp only [add_mul, one_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
  · intro hi
    obtain ⟨f, hm, h⟩ := mellin_representative F
    refine ⟨f, (weighted_log _ _).2 ⟨hm, (weighted_ae_integrable (fun r => 1 + r) h).2 ?_⟩, h⟩
    have h₂ : Integrable (fun t : ℝ => ‖(𝓕 F : H) t‖ ^ 2) :=
      (Lp.memLp (𝓕 F : H)).integrable_norm_pow (p := 2) (by decide)
    simpa only [add_mul, one_mul] using h₂.fun_add hi

private theorem mellin_weak_counterexample :
    ∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ ¬ ∃ F, mellin f F := by
  let g : ℝ → ℂ := (Ioi 0).indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
  have hgn (t : ℝ) : ‖g t‖ ^ 2 = (Ioi 0).indicator (fun _ => (1 : ℝ)) t := by
    by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [g, ht]
  refine ⟨fromLog g, (weighted_log _ _).2 ⟨measurable_fromLog hg, ?_⟩, ?_⟩
  · rw [liftLog_fromLog]
    simp only [hgn, ← Set.indicator_mul_right (Ioi (0 : ℝ))
      (fun t => (1 + exp t)⁻¹) (fun _ => (1 : ℝ))]
    apply (integrable_indicator_iff measurableSet_Ioi).2
    refine (integrableOn_exp_neg_Ioi 0).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    simp only [mul_one, Real.norm_of_nonneg (show 0 ≤ (1 + exp t)⁻¹ by positivity), exp_neg]
    exact inv_anti₀ (exp_pos t) (le_add_of_nonneg_left zero_le_one)
  · intro h
    have hi := ((weighted_log _ _).1 ((mellin_unweighted _ (measurable_fromLog hg)).1 h)).2
    rw [liftLog_fromLog] at hi
    simp only [one_mul, hgn] at hi
    have hc := (integrable_indicator_iff measurableSet_Ioi).1 hi
    simpa [IntegrableOn, integrable_const_iff, isFiniteMeasure_iff] using hc

private theorem mellin_weak_range (F : H) :
    ∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ mellin f F := by
  obtain ⟨f, hm, h⟩ := mellin_representative F
  refine ⟨f, (weighted_log _ _).2 ⟨hm, (weighted_ae_integrable (fun r => (1 + r)⁻¹) h).2 ?_⟩, h⟩
  refine ((Lp.memLp (𝓕 F : H)).integrable_norm_pow (p := 2) (by decide)).mono'
    ((by fun_prop : Measurable (fun t : ℝ => (1 + exp t)⁻¹)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 F : H)).norm.pow 2))
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (exp_pos t).le))

end OMA.S_mo_308355

open OMA.S_mo_308355 in
theorem OMA.solution : type_of% @OMA.S_mo_308355.main := by
  exact ⟨mellin_schwartz, mellin_unweighted, mellin_plus_exists, mellin_plus_range,
    mellin_weak_counterexample, mellin_weak_range⟩
