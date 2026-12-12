import OMAStatements.S_mo_308355
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set Real FourierTransform

namespace OMA.S_mo_308355.Pf

theorem cov_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℝ → E) :
    ∫ y in Ioi 0, φ y = ∫ t, exp t • φ (exp t) := by
  have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) (exp_injective.injOn) φ
  simpa [abs_of_pos (exp_pos _), Real.range_exp] using this

theorem cov_ion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : ℝ → E) :
    IntegrableOn φ (Ioi 0) ↔ Integrable (fun t => exp t • φ (exp t)) := by
  have := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) (exp_injective.injOn) φ
  simpa [abs_of_pos (exp_pos _), Real.range_exp] using this

theorem norm_liftLog (f : ℝ → ℂ) (t : ℝ) :
    ‖liftLog f t‖ ^ 2 = exp t * ‖f (exp t)‖ ^ 2 := by
  rw [liftLog, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (exp_pos t).le]

theorem meas_liftLog {f : ℝ → ℂ} (hf : Measurable f) : Measurable (liftLog f) := by
  unfold liftLog
  fun_prop

theorem memLp_iff {f : ℝ → ℂ} (hf : Measurable f) :
    MemLp (liftLog f) 2 ↔ IntegrableOn (fun r => ‖f r‖ ^ 2) (Ioi 0) := by
  rw [memLp_two_iff_integrable_sq_norm (meas_liftLog hf).aestronglyMeasurable, cov_ion]
  simp only [norm_liftLog, smul_eq_mul]

theorem exists_iff (f : ℝ → ℂ) : (∃ F, mellin f F) ↔ MemLp (liftLog f) 2 := by
  constructor
  · rintro ⟨F, g, hg, _⟩
    exact (Lp.memLp g).ae_eq hg.symm
  · intro h
    exact ⟨_, h.toLp, h.coeFn_toLp.symm, rfl⟩

noncomputable def fOf (g : ℝ → ℂ) (r : ℝ) : ℂ := ((√r : ℝ) : ℂ)⁻¹ * g (Real.log r)

theorem liftLog_fOf (g : ℝ → ℂ) : liftLog (fOf g) = g := by
  funext t
  have : ((√(exp t) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (exp_pos t)).ne'
  rw [liftLog, fOf, Real.log_exp, mul_inv_cancel_left₀ this]

theorem meas_fOf {g : ℝ → ℂ} (hg : Measurable g) : Measurable (fOf g) := by
  unfold fOf
  fun_prop

theorem norm_fOf (g : ℝ → ℂ) (t : ℝ) : ‖fOf g (exp t)‖ ^ 2 = (exp t)⁻¹ * ‖g t‖ ^ 2 := by
  rw [fOf, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (exp_pos t).le, Real.log_exp]

theorem wt_fOf (w : ℝ → ℝ) (g : ℝ → ℂ) :
    IntegrableOn (fun r => w r * ‖fOf g r‖ ^ 2) (Ioi 0) ↔
      Integrable (fun t => w (exp t) * ‖g t‖ ^ 2) := by
  rw [cov_ion]
  apply integrable_congr
  refine Filter.Eventually.of_forall fun t => ?_
  simp only [smul_eq_mul, norm_fOf]
  field_simp

theorem cpow_exp (t : ℝ) (z : ℂ) : ((exp t : ℝ) : ℂ) ^ z = Complex.exp (t * z) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [pi_pos]) (by simpa using pi_nonneg)]

theorem p1_formula (f : ℝ → ℂ) (ξ : ℝ) :
    (√(2 * π) : ℂ) * integralM f (2 * π * ξ) = 𝓕⁻ (liftLog f) ξ := by
  have h2 : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.2 (by positivity)).ne'
  rw [integralM, mul_inv_cancel_left₀ h2, cov_int, Real.fourierInv_eq']
  congr 1
  funext t
  rw [kernel, liftLog, cpow_exp, Complex.real_smul, Complex.ofReal_exp,
    ← Real.exp_half, Complex.ofReal_exp, real_inner_eq_re_inner]
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  rw [RCLike.re_to_real, smul_eq_mul, ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add,
    ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem part1 (f : ℝ → ℂ) (g : SchwartzMap ℝ ℂ) (hfg : liftLog f = (g : ℝ → ℂ)) (F : H) :
    mellin f F ↔ (F : ℝ → ℂ) =ᵐ[volume]
      (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) := by
  have hfun : (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) = ⇑(𝓕⁻ g : SchwartzMap ℝ ℂ) := by
    funext ξ
    rw [p1_formula, hfg, SchwartzMap.fourierInv_coe]
  rw [hfun]
  have hG : 𝓕⁻ (g.toLp 2 : H) = (𝓕⁻ g : SchwartzMap ℝ ℂ).toLp 2 := SchwartzMap.toLp_fourierInv_eq g
  constructor
  · rintro ⟨g', hg', rfl⟩
    have : g' = (g.toLp 2 : H) := by
      apply Lp.ext
      rw [hfg] at hg'
      exact hg'.symm.trans (g.coeFn_toLp 2).symm
    subst this
    rw [hG]
    exact SchwartzMap.coeFn_toLp (𝓕⁻ g : SchwartzMap ℝ ℂ) 2
  · intro h
    refine ⟨g.toLp 2, ?_, ?_⟩
    · rw [hfg]; exact (g.coeFn_toLp 2).symm
    · rw [hG]
      apply Lp.ext
      have h3 := SchwartzMap.coeFn_toLp (𝓕⁻ g : SchwartzMap ℝ ℂ) 2
      exact h3.trans h.symm

theorem part2 (f : ℝ → ℂ) (hf : Measurable f) :
    (∃ F, mellin f F) ↔ weighted (fun _ => 1) f := by
  rw [exists_iff, memLp_iff hf, weighted]
  simp [hf]

theorem part3 (f : ℝ → ℂ) (hw : weighted (fun r => 1 + r) f) : ∃ F, mellin f F := by
  rw [exists_iff, memLp_iff hw.1]
  refine Integrable.mono' hw.2 (by have := hw.1; fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) < r := hr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ‖f r‖]

theorem sq_int (g : H) : Integrable (fun t => ‖(g : ℝ → ℂ) t‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)

theorem part4 (F : H) : (∃ f, weighted (fun r => 1 + r) f ∧ mellin f F) ↔
      Integrable (fun t : ℝ => exp t * ‖(𝓕 F : H) t‖ ^ 2) := by
  constructor
  · rintro ⟨f, hw, g, hg, hF⟩
    have hFg : 𝓕 F = g := by rw [← hF]; exact FourierTransform.fourier_fourierInv_eq g
    have h1 : IntegrableOn (fun r => r * ‖f r‖ ^ 2) (Ioi 0) := by
      refine Integrable.mono' hw.2 (by have := hw.1; fun_prop) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
      have hr' : (0 : ℝ) < r := hr
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ‖f r‖]
    have h2 := (cov_ion _).1 h1
    refine h2.congr ?_
    rw [hFg]
    filter_upwards [hg] with t ht
    rw [← ht, norm_liftLog, smul_eq_mul]
  · intro h
    have hgm : Measurable ((𝓕 F : H) : ℝ → ℂ) := (Lp.stronglyMeasurable _).measurable
    refine ⟨fOf ((𝓕 F : H) : ℝ → ℂ), ⟨meas_fOf hgm, ?_⟩, 𝓕 F, ?_,
      FourierTransform.fourierInv_fourier_eq F⟩
    · refine (wt_fOf (fun r => 1 + r) _).2 ?_
      refine ((sq_int (𝓕 F)).add h).congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [Pi.add_apply]
      ring
    · rw [liftLog_fOf]

theorem part5 : ∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ ¬ ∃ F, mellin f F := by
  let g0 : ℝ → ℂ := indicator (Ioi 0) (fun _ => 1)
  have hg0 : Measurable g0 := measurable_const.indicator measurableSet_Ioi
  have hn : ∀ t, ‖g0 t‖ ^ 2 = indicator (Ioi 0) (fun _ => (1 : ℝ)) t := by
    intro t
    by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [g0, ht]
  refine ⟨fOf g0, ⟨meas_fOf hg0, ?_⟩, ?_⟩
  · refine (wt_fOf (fun r => (1 + r)⁻¹) g0).2 ?_
    have e : (fun t => (fun r : ℝ => (1 + r)⁻¹) (exp t) * ‖g0 t‖ ^ 2) =
        indicator (Ioi 0) (fun t => (1 + exp t)⁻¹) := by
      funext t
      rw [hn]
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht]
    rw [e, integrable_indicator_iff measurableSet_Ioi]
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 one_pos) (by fun_prop) ?_
    refine Filter.Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), neg_one_mul, Real.exp_neg]
    exact inv_anti₀ (exp_pos t) (by linarith)
  · rw [part2 _ (meas_fOf hg0)]
    intro hw
    have h1 := (wt_fOf (fun _ => 1) g0).1 hw.2
    have e : (fun t => (fun _ : ℝ => (1 : ℝ)) (exp t) * ‖g0 t‖ ^ 2) =
        indicator (Ioi 0) (fun _ => (1 : ℝ)) := by
      funext t
      rw [hn, one_mul]
    rw [e, integrable_indicator_iff measurableSet_Ioi, integrableOn_const_iff] at h1
    simp [Real.volume_Ioi] at h1

theorem part6 (F : H) : ∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ mellin f F := by
  have hgm : Measurable ((𝓕 F : H) : ℝ → ℂ) := (Lp.stronglyMeasurable _).measurable
  refine ⟨fOf ((𝓕 F : H) : ℝ → ℂ), ⟨meas_fOf hgm, ?_⟩, 𝓕 F, ?_,
    FourierTransform.fourierInv_fourier_eq F⟩
  · refine (wt_fOf (fun r => (1 + r)⁻¹) _).2 ?_
    refine (sq_int (𝓕 F)).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    have h0 : 0 < (1 + exp t)⁻¹ := by positivity
    have h1 : (1 + exp t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [exp_pos t])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖((𝓕 F : H) : ℝ → ℂ) t‖]
  · rw [liftLog_fOf]

end OMA.S_mo_308355.Pf

open OMA.S_mo_308355.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_308355.main :=
  ⟨part1, part2, part3, part4, part5, part6⟩
