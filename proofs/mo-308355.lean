import OMAStatements.S_mo_308355

open MeasureTheory Set Real FourierTransform OMA.S_mo_308355
noncomputable section
namespace MellinRange

lemma changeWeight (w : ℝ → ℝ) {f : ℝ → ℂ} (hf : Measurable f) :
    weighted w f ↔ Integrable (fun t => w (exp t) * ‖liftLog f t‖ ^ 2) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := univ) MeasurableSet.univ (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt)
    exp_injective.injOn (fun r => w r * ‖f r‖ ^ 2)
  rw [image_univ, range_exp, integrableOn_univ] at h
  rw [weighted, and_iff_right hf, h]
  apply integrable_congr
  filter_upwards with t
  rw [abs_of_pos (exp_pos t), smul_eq_mul, liftLog, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt (exp_pos t).le]
  ring

lemma logMeas {f : ℝ → ℂ} (hf : Measurable f) : Measurable (liftLog f) := by
  unfold liftLog
  fun_prop

lemma domain {f : ℝ → ℂ} (hf : Measurable f) :
    (∃ F, mellin f F) ↔ weighted (fun _ => 1) f := by
  rw [changeWeight _ hf]
  simp only [one_mul]
  rw [← memLp_two_iff_integrable_sq_norm (logMeas hf).aestronglyMeasurable]
  constructor
  · rintro ⟨_, g, hg, _⟩
    exact (Lp.memLp g).ae_eq hg.symm
  · intro h
    exact ⟨_, h.toLp _, h.coeFn_toLp.symm, rfl⟩

def back (g : ℝ → ℂ) (r : ℝ) : ℂ := g (log r) / (√r : ℂ)

lemma backMeas {g : ℝ → ℂ} (hg : Measurable g) : Measurable (back g) := by
  unfold back
  fun_prop

lemma cancel (g : ℝ → ℂ) : liftLog (back g) = g := by
  funext t
  unfold liftLog back
  rw [log_exp, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sqrt_pos.2 (exp_pos t)).ne')]

lemma sqInt (g : H) : Integrable (fun t => ‖g t‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.stronglyMeasurable g).aestronglyMeasurable).mp
    (Lp.memLp g)

lemma splitWeight (g : ℝ → ℂ) (hg : Measurable g) :
    Integrable (fun t => (1 + exp t) * ‖g t‖ ^ 2) ↔
    Integrable (fun t => ‖g t‖ ^ 2) ∧ Integrable (fun t => exp t * ‖g t‖ ^ 2) := by
  simp only [add_mul, one_mul]
  constructor
  · intro h
    constructor
    · apply h.mono' (by fun_prop)
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (by positivity)
    · apply h.mono' (by fun_prop)
      filter_upwards with t
      rw [Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
  · exact fun h => h.1.add h.2

lemma inverseGraph (F : H) : mellin (back (𝓕 F : H)) F :=
  ⟨𝓕 F, by rw [cancel], fourierInv_fourier_eq F⟩

lemma obstruction : ∃ f, weighted (fun r => (1 + r)⁻¹) f ∧ ¬ ∃ F, mellin f F := by
  let g : ℝ → ℂ := (Ioi 0).indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator measurableSet_Ioi
  refine ⟨back g, ?_, ?_⟩
  · rw [changeWeight _ (backMeas hg), cancel]
    apply ((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_exp_neg_Ioi 0)).mono' (by fun_prop)
    filter_upwards with t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [g, indicator_of_mem ht, norm_one, one_pow, mul_one, exp_neg]
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (exp_pos _) (le_add_of_nonneg_left zero_le_one)
    · simp [g, ht]
  · rw [domain (backMeas hg), changeWeight _ (backMeas hg), cancel]
    intro h
    have bad : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi 0) := by
      apply h.integrableOn.congr_fun _ measurableSet_Ioi
      intro t ht
      simp [g, ht]
    simp [integrableOn_const_iff, Real.volume_Ioi] at bad

lemma formula (f : ℝ → ℂ) (ξ : ℝ) :
    (𝓕⁻ (liftLog f)) ξ = (√(2 * π) : ℂ) * integralM f (2 * π * ξ) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn
    (kernel f (2 * π * ξ))
  rw [image_univ, range_exp, setIntegral_univ] at h
  have hn : (√(2 * π) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos.2 (by positivity)).ne'
  rw [integralM, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, h, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with t
  have hs : √(exp t) = exp (t / 2) := by
    rw [← sqrt_sq (exp_pos (t / 2)).le, sq, ← exp_add, add_halves]
  rw [abs_of_pos (exp_pos t), Complex.real_smul, kernel,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos t).ne'),
    ← Complex.ofReal_log (exp_pos t).le, log_exp, liftLog, hs,
    smul_eq_mul, real_inner_comm, Real.inner_apply, ← mul_assoc, ← mul_assoc,
    Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← mul_assoc (Complex.exp (t : ℂ)), ← Complex.exp_add]
  push_cast
  ring_nf

lemma bridge (f : ℝ → ℂ) (g : SchwartzMap ℝ ℂ) (hg : liftLog f = (g : ℝ → ℂ))
    (F : H) : mellin f F ↔ (F : ℝ → ℂ) =ᵐ[volume]
      (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) := by
  have he : liftLog f =ᵐ[volume] (g.toLp 2 : ℝ → ℂ) := by
    rw [hg]
    exact (g.coeFn_toLp 2 volume).symm
  have hi : (𝓕⁻ (g.toLp 2) : H) =ᵐ[volume]
      (fun ξ => (√(2 * π) : ℂ) * integralM f (2 * π * ξ)) := by
    rw [SchwartzMap.toLp_fourierInv_eq]
    apply ((𝓕⁻ g).coeFn_toLp 2 volume).trans
    rw [SchwartzMap.fourierInv_coe, ← hg]
    exact Filter.Eventually.of_forall (formula f)
  constructor
  · rintro ⟨u, hu, rfl⟩
    have : u = g.toLp 2 := Lp.ext (hu.symm.trans he)
    rwa [this]
  · intro h
    exact ⟨_, he, Lp.ext (hi.trans h.symm)⟩

end MellinRange

open MellinRange

theorem OMA.solution : type_of% @OMA.S_mo_308355.main := by
  refine ⟨bridge, fun _ hf => domain hf, ?_, ?_, obstruction, ?_⟩
  · intro f hf
    have hm := hf.1
    rw [domain hm, changeWeight _ hm]
    simp only [one_mul]
    exact ((splitWeight _ (logMeas hm)).mp ((changeWeight _ hm).mp hf)).1
  · intro F
    constructor
    · rintro ⟨f, hf, g, hg, rfl⟩
      rw [fourier_fourierInv_eq]
      have h := ((splitWeight _ (logMeas hf.1)).mp ((changeWeight _ hf.1).mp hf)).2
      apply h.congr
      filter_upwards [hg] with t ht
      simp only [ht]
    · intro h
      refine ⟨_, ?_, inverseGraph F⟩
      have hm := (Lp.stronglyMeasurable (𝓕 F : H)).measurable
      rw [changeWeight _ (backMeas hm), cancel, splitWeight _ hm]
      exact ⟨sqInt _, h⟩
  · intro F
    refine ⟨_, ?_, inverseGraph F⟩
    have hm := (Lp.stronglyMeasurable (𝓕 F : H)).measurable
    rw [changeWeight _ (backMeas hm), cancel]
    apply (sqInt (𝓕 F)).mono' (by fun_prop)
    filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀
      (le_add_of_nonneg_right (exp_pos t).le))

