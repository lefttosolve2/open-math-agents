import OMAStatements.S_mo_483068

open scoped FourierTransform
open MeasureTheory Set

lemma lap_cos {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0:ℝ), Real.exp (-s * x) * Real.cos x = s / (s ^ 2 + 1) := by
  have h := integral_exp_mul_complex_Ioi (a := ((-s : ℝ) : ℂ) + Complex.I) (by simp [hs]) 0
  have h2 := congrArg Complex.re h
  have hint := integrableOn_exp_mul_complex_Ioi (a := ((-s : ℝ) : ℂ) + Complex.I) (by simp [hs]) 0
  have h4 := integral_re hint
  simp only [RCLike.re_to_complex] at h4
  rw [← h4] at h2
  have h3 : ∀ x : ℝ, (Complex.exp ((((-s : ℝ) : ℂ) + Complex.I) * (x : ℂ))).re
      = Real.exp (-s * x) * Real.cos x := by
    intro x
    rw [Complex.exp_re]
    simp
  simp_rw [h3] at h2
  rw [h2]
  have hne : (((-s : ℝ) : ℂ) + Complex.I) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp at this
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.div_re, Complex.neg_re,
    Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.normSq_apply,
    Complex.neg_im, Complex.one_im, Complex.add_im, Complex.ofReal_im, Complex.I_im]
  field_simp
  ring

lemma lap_cos_int {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => Real.exp (-s * x) * Real.cos x) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0) ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-s * x) * Real.cos x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one x)

lemma lap_sx {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi (0:ℝ), s * Real.exp (-(s * x)) = 1 / x ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := x) (by norm_num) hx
  have e1 : ∀ t : ℝ, t ^ ((2:ℝ) - 1) * Real.exp (-(x * t)) = t * Real.exp (-(t * x)) := by
    intro t
    rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm x t]
  simp_rw [e1] at h
  rw [h, Real.Gamma_two, Real.rpow_two]
  ring

lemma G_inner {s : ℝ} (hs : 0 < s) :
    ∫ x in Ioi (0:ℝ), (1 - Real.cos x) * (s * Real.exp (-(s * x))) = 1 / (1 + s ^ 2) := by
  have e : ∀ x : ℝ, (1 - Real.cos x) * (s * Real.exp (-(s * x)))
      = s * Real.exp (-s * x) - s * (Real.exp (-s * x) * Real.cos x) := by
    intro x
    rw [neg_mul]
    ring
  simp_rw [e]
  have i1 := integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0
  rw [integral_sub (i1.const_mul s) ((lap_cos_int hs).const_mul s), integral_const_mul,
    integral_const_mul, lap_cos hs, integral_exp_mul_Ioi (by linarith : -s < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp
  ring

lemma G_inner_nonneg {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => (1 - Real.cos x) * (s * Real.exp (-(s * x)))) (Ioi 0) := by
  have e : ∀ x : ℝ, (1 - Real.cos x) * (s * Real.exp (-(s * x)))
      = s * Real.exp (-s * x) - s * (Real.exp (-s * x) * Real.cos x) := by
    intro x
    rw [neg_mul]
    ring
  simp_rw [e]
  exact ((integrableOn_exp_mul_Ioi (by linarith : -s < 0) 0).const_mul s).sub
    ((lap_cos_int hs).const_mul s)

lemma K0 : IntegrableOn (fun x : ℝ => (1 - Real.cos x) / x ^ 2) (Ioi 0) ∧
    ∫ x in Ioi (0:ℝ), (1 - Real.cos x) / x ^ 2 = Real.pi / 2 := by
  set G : ℝ × ℝ → ℝ := fun p => (1 - Real.cos p.1) * (p.2 * Real.exp (-(p.2 * p.1))) with hG
  have hGc : Continuous G := by
    simp only [hG]
    fun_prop
  have hint : Integrable G ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff' hGc.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
      exact G_inner_nonneg hs
    · have : (fun s : ℝ => ∫ x, ‖G (x, s)‖ ∂(volume.restrict (Ioi (0:ℝ)))) =ᵐ[volume.restrict (Ioi (0:ℝ))]
          fun s => 1 / (1 + s ^ 2) := by
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
        show (∫ x in Ioi (0:ℝ), ‖G (x, s)‖) = 1 / (1 + s ^ 2)
        rw [← G_inner hs]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        simp only [hG]
        rw [Real.norm_eq_abs, abs_of_nonneg]
        have hx' : (0:ℝ) < s := hs
        have := Real.cos_le_one x
        have h2 : 0 ≤ s * Real.exp (-(s * x)) := by positivity
        have h3 : 0 ≤ 1 - Real.cos x := by linarith
        positivity
      refine Integrable.congr ?_ this.symm
      have h5 : IntegrableOn (fun s : ℝ => 1 / (1 + s ^ 2)) (Ioi 0) := by
        simpa [one_div] using integrable_inv_one_add_sq.integrableOn (s := Ioi (0:ℝ))
      exact h5
  have hswap := integral_integral_swap (f := fun x s => (1 - Real.cos x) * (s * Real.exp (-(s * x)))) hint
  have e1 : ∀ x ∈ Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), (1 - Real.cos x) * (s * Real.exp (-(s * x)))
      = (1 - Real.cos x) / x ^ 2 := by
    intro x hx
    rw [integral_const_mul, lap_sx hx]
    ring
  have e2 : ∀ s ∈ Ioi (0:ℝ), ∫ x in Ioi (0:ℝ), (1 - Real.cos x) * (s * Real.exp (-(s * x)))
      = 1 / (1 + s ^ 2) := fun s hs => G_inner hs
  have hL : ∫ x in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), (1 - Real.cos x) * (s * Real.exp (-(s * x)))
      = ∫ x in Ioi (0:ℝ), (1 - Real.cos x) / x ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioi e1
  have hR : ∫ s in Ioi (0:ℝ), ∫ x in Ioi (0:ℝ), (1 - Real.cos x) * (s * Real.exp (-(s * x)))
      = Real.pi / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi e2]
    simp
  refine ⟨?_, by rw [← hL, hswap, hR]⟩
  have h6 := hint.integral_prod_left
  refine Integrable.congr h6 ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
  exact e1 x hx

lemma integrable_abs_of {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have hf' : IntegrableOn (fun x => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf'
  have := int_Iic.union hf'
  rw [Iic_union_Ioi] at this
  simpa using this

lemma K1 (a : ℝ) : Integrable (fun x : ℝ => (1 - Real.cos (a * x)) / x ^ 2) ∧
    ∫ x : ℝ, (1 - Real.cos (a * x)) / x ^ 2 = Real.pi * |a| := by
  have hcos : ∀ x : ℝ, Real.cos (a * x) = Real.cos (|a| * x) := by
    intro x
    rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, neg_mul, Real.cos_neg]
  simp_rw [hcos]
  rcases eq_or_lt_of_le (abs_nonneg a) with h0 | hpos
  · rw [← h0]
    simp
  set b := |a| with hb
  have hI : IntegrableOn (fun x : ℝ => (1 - Real.cos (b * x)) / x ^ 2) (Ioi 0) := by
    have h1 := (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ => (1 - Real.cos y) / y ^ 2) 0 hpos).2
      (by simpa using K0.1)
    have h2 : IntegrableOn (fun x : ℝ => b ^ 2 * ((1 - Real.cos (b * x)) / (b * x) ^ 2)) (Ioi 0) :=
      Integrable.const_mul h1 _
    refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : (0:ℝ) < x := hx
    beta_reduce
    rw [mul_pow]
    field_simp
  have hE : ∫ x in Ioi (0:ℝ), (1 - Real.cos (b * x)) / x ^ 2 = b * (Real.pi / 2) := by
    have h1 := integral_comp_mul_left_Ioi (fun y : ℝ => (1 - Real.cos y) / y ^ 2) 0 hpos
    rw [mul_zero, K0.2] at h1
    have h2 : ∫ x in Ioi (0:ℝ), (1 - Real.cos (b * x)) / x ^ 2
        = ∫ x in Ioi (0:ℝ), b ^ 2 * ((1 - Real.cos (b * x)) / (b * x) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx' : (0:ℝ) < x := hx
      rw [mul_pow]
      field_simp
    rw [h2, integral_const_mul, h1]
    simp only [smul_eq_mul]
    field_simp
  have heven : (fun x : ℝ => (1 - Real.cos (b * x)) / x ^ 2)
      = fun x => (fun t : ℝ => (1 - Real.cos (b * t)) / t ^ 2) |x| := by
    funext x
    show (1 - Real.cos (b * x)) / x ^ 2 = (1 - Real.cos (b * |x|)) / |x| ^ 2
    rw [sq_abs]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  refine ⟨?_, ?_⟩
  · rw [heven]
    exact integrable_abs_of hI
  · rw [heven, integral_comp_abs (f := fun t : ℝ => (1 - Real.cos (b * t)) / t ^ 2), hE]
    ring

lemma core (u φ : ℝ → ℝ) (hu : Integrable u) (hu1 : Integrable (fun t => t * u t))
    (hφ : ∀ x, φ x = ∫ t, u t * Real.cos (2 * Real.pi * t * x)) :
    Integrable (fun x => (φ 0 - φ x) / x ^ 2) ∧
    ∫ x, (φ 0 - φ x) / x ^ 2 = 2 * Real.pi ^ 2 * ∫ t, |t| * u t := by
  set H : ℝ × ℝ → ℝ := fun p => u p.2 * ((1 - Real.cos (2 * Real.pi * p.2 * p.1)) / p.1 ^ 2) with hH
  have hmeas : AEStronglyMeasurable H (volume.prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => u p.2) (volume.prod volume) :=
      hu.aestronglyMeasurable.comp_snd
    have h2 : Measurable (fun p : ℝ × ℝ => (1 - Real.cos (2 * Real.pi * p.2 * p.1)) / p.1 ^ 2) := by
      fun_prop
    exact h1.mul h2.aestronglyMeasurable
  have hint : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
    · exact (K1 (2 * Real.pi * t)).1.const_mul (u t)
    · have : (fun t : ℝ => ∫ x, ‖H (x, t)‖) = fun t => 2 * Real.pi ^ 2 * ‖t * u t‖ := by
        funext t
        have hnn : ∀ x : ℝ, ‖H (x, t)‖ = |u t| * ((1 - Real.cos (2 * Real.pi * t * x)) / x ^ 2) := by
          intro x
          simp only [hH]
          have hk : 0 ≤ (1 - Real.cos (2 * Real.pi * t * x)) / x ^ 2 := by
            have := Real.cos_le_one (2 * Real.pi * t * x)
            exact div_nonneg (by linarith) (by positivity)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk]
        simp_rw [hnn]
        rw [integral_const_mul, (K1 (2 * Real.pi * t)).2, norm_mul, Real.norm_eq_abs,
          Real.norm_eq_abs]
        simp only [abs_mul, abs_of_pos Real.pi_pos, abs_two]
        ring
      rw [this]
      exact hu1.norm.const_mul _
  have hswap := integral_integral_swap (f := fun x t => u t * ((1 - Real.cos (2 * Real.pi * t * x)) / x ^ 2)) hint
  have hcosint : ∀ x : ℝ, Integrable (fun t => u t * Real.cos (2 * Real.pi * t * x)) := by
    intro x
    refine Integrable.mono' hu.norm ?_ ?_
    · exact hu.aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ => Real.cos (2 * Real.pi * t * x)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using Real.abs_cos_le_one _)
  have hin : ∀ x : ℝ, ∫ t, u t * ((1 - Real.cos (2 * Real.pi * t * x)) / x ^ 2)
      = (φ 0 - φ x) / x ^ 2 := by
    intro x
    have e : ∀ t : ℝ, u t * ((1 - Real.cos (2 * Real.pi * t * x)) / x ^ 2)
        = (u t - u t * Real.cos (2 * Real.pi * t * x)) / x ^ 2 := by
      intro t
      ring
    simp_rw [e]
    rw [integral_div, integral_sub hu (hcosint x), hφ x, hφ 0]
    simp
  have hout : ∀ t : ℝ, ∫ x, u t * ((1 - Real.cos (2 * Real.pi * t * x)) / x ^ 2)
      = 2 * Real.pi ^ 2 * (|t| * u t) := by
    intro t
    rw [integral_const_mul, (K1 (2 * Real.pi * t)).2]
    simp only [abs_mul, abs_of_pos Real.pi_pos, abs_two]
    ring
  simp_rw [hin, hout] at hswap
  refine ⟨?_, ?_⟩
  · have h6 := hint.integral_prod_left
    simp only [H] at h6
    simp_rw [hin] at h6
    exact h6
  · rw [hswap, integral_const_mul]

lemma cont_integrable {φ : ℝ → ℝ} (hc : Continuous φ) (hs : Function.support φ ⊆ Icc (-1) 1) :
    Integrable φ := by
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_)
  intro x hx
  by_contra h
  exact hx (hs h)

lemma fourier_re_im {φ : ℝ → ℝ} (hc : Continuous φ) (hev : ∀ x, φ (-x) = φ x)
    (hs : Function.support φ ⊆ Icc (-1) 1) (t : ℝ) :
    (𝓕 (fun x => (φ x : ℂ)) t).re = ∫ v, φ v * Real.cos (2 * Real.pi * v * t) ∧
    (𝓕 (fun x => (φ x : ℂ)) t).im = 0 := by
  have hint : Integrable (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I) • (φ v : ℂ)) := by
    refine Integrable.mono' (cont_integrable hc hs).norm ?_ ?_
    · exact (by fun_prop : Continuous fun v : ℝ => Complex.exp (((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I) • (φ v : ℂ)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [Real.fourier_real_eq_integral_exp_smul]
  constructor
  · rw [← RCLike.re_to_complex, ← integral_re hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul, RCLike.re_to_complex, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [show -2 * Real.pi * v * t = -(2 * Real.pi * v * t) by ring, Real.cos_neg]
    ring
  · rw [← RCLike.im_to_complex, ← integral_im hint]
    have hodd : ∀ v : ℝ, (RCLike.im (Complex.exp (((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I) • (φ v : ℂ)))
        = -(φ v * Real.sin (2 * Real.pi * v * t)) := by
      intro v
      simp only [smul_eq_mul, RCLike.im_to_complex, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
      rw [show -2 * Real.pi * v * t = -(2 * Real.pi * v * t) by ring, Real.sin_neg]
      ring
    simp_rw [hodd]
    rw [integral_neg]
    have h2 := integral_neg_eq_self (fun v : ℝ => φ v * Real.sin (2 * Real.pi * v * t)) volume
    have h3 : ∀ v : ℝ, φ (-v) * Real.sin (2 * Real.pi * (-v) * t) = -(φ v * Real.sin (2 * Real.pi * v * t)) := by
      intro v
      rw [hev v, show 2 * Real.pi * (-v) * t = -(2 * Real.pi * v * t) by ring, Real.sin_neg]
      ring
    simp_rw [h3, integral_neg] at h2
    linarith

lemma inv_formula {φ : ℝ → ℝ} (hc : Continuous φ) (hev : ∀ x, φ (-x) = φ x)
    (hs : Function.support φ ⊆ Icc (-1) 1) (hint : Integrable (𝓕 (fun x => (φ x : ℂ))))
    (x : ℝ) :
    φ x = ∫ t, (𝓕 (fun x => (φ x : ℂ)) t).re * Real.cos (2 * Real.pi * t * x) := by
  have hf : Integrable (fun x => (φ x : ℂ)) := (cont_integrable hc hs).ofReal
  have hcc : Continuous (fun x => (φ x : ℂ)) := by fun_prop
  have hinv := hf.fourierInv_fourier_eq hint hcc.continuousAt (v := x)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have hreal : ∀ v : ℝ, 𝓕 (fun x => (φ x : ℂ)) v = ((𝓕 (fun x => (φ x : ℂ)) v).re : ℂ) := by
    intro v
    apply Complex.ext
    · simp
    · simp [(fourier_re_im hc hev hs v).2]
  have hint2 : Integrable (fun v : ℝ => Complex.exp (((-2 * Real.pi * v * (-x) : ℝ) : ℂ) * Complex.I) •
      𝓕 (fun x => (φ x : ℂ)) v) := by
    refine Integrable.mono' hint.norm ?_ ?_
    · simp only [smul_eq_mul]
      exact (by fun_prop : Continuous fun v : ℝ => Complex.exp (((-2 * Real.pi * v * (-x) : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable.mul hint.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 := congrArg Complex.re hinv
  rw [← RCLike.re_to_complex, ← integral_re hint2] at h2
  rw [Complex.ofReal_re] at h2
  rw [← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  beta_reduce
  rw [hreal v]
  simp only [smul_eq_mul, RCLike.re_to_complex, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [show -2 * Real.pi * v * -x = (2 * Real.pi * v * x) by ring]
  ring

lemma master {φ : ℝ → ℝ} (hc : Continuous φ) (hev : ∀ x, φ (-x) = φ x)
    (hs : Function.support φ ⊆ Icc (-1) 1) (hint : Integrable (𝓕 (fun x => (φ x : ℂ))))
    (hint1 : Integrable (fun t : ℝ => (t : ℂ) * 𝓕 (fun x => (φ x : ℂ)) t)) :
    Integrable (fun x => (φ 0 - φ x) / x ^ 2) ∧
    ∫ x, (φ 0 - φ x) / x ^ 2 =
      4 * Real.pi ^ 2 * ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re := by
  set u : ℝ → ℝ := fun t => (𝓕 (fun x => (φ x : ℂ)) t).re with hu_def
  have hu : Integrable u := hint.re
  have hu1 : Integrable (fun t => t * u t) := by
    have := hint1.re
    simpa [hu_def] using this
  have hcore := core u φ hu hu1 (inv_formula hc hev hs hint)
  have hue : ∀ t : ℝ, u |t| = u t := by
    intro t
    have e : ∀ s : ℝ, u s = ∫ v, φ v * Real.cos (2 * Real.pi * v * s) := fun s => (fourier_re_im hc hev hs s).1
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, e, e]
      simp_rw [mul_neg, Real.cos_neg]
  have habs : ∫ t, |t| * u t = 2 * ∫ t in Ioi (0:ℝ), t * u t := by
    have := integral_comp_abs (f := fun s : ℝ => s * u s)
    simp only [hue] at this
    exact this
  refine ⟨hcore.1, ?_⟩
  rw [hcore.2, habs]
  ring

lemma g_double {φ : ℝ → ℝ} (hev : ∀ x, φ (-x) = φ x) :
    ∫ x, (φ 0 - φ x) / x ^ 2 = 2 * ∫ x in Ioi (0:ℝ), (φ 0 - φ x) / x ^ 2 := by
  have := integral_comp_abs (f := fun s : ℝ => (φ 0 - φ s) / s ^ 2)
  have e : ∀ x : ℝ, (φ 0 - φ |x|) / |x| ^ 2 = (φ 0 - φ x) / x ^ 2 := by
    intro x
    rw [sq_abs]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, hev]
  simp only [e] at this
  exact this

lemma tail_int {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => 1 / x ^ 2) (Ioi r) ∧ ∫ x in Ioi r, 1 / x ^ 2 = 1 / r := by
  have e : ∀ x ∈ Ioi r, 1 / x ^ 2 = x ^ (-2 : ℝ) := by
    intro x hx
    have hx' : 0 < x := lt_trans hr hx
    rw [Real.rpow_neg hx'.le, Real.rpow_two, one_div]
  refine ⟨?_, ?_⟩
  · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hr).congr_fun (fun x hx => (e x hx).symm)
      measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi e, integral_Ioi_rpow_of_lt (by norm_num) hr]
    norm_num
    rw [Real.rpow_neg_one]

lemma g_lower {φ : ℝ → ℝ} (hev : ∀ x, φ (-x) = φ x) (hs : Function.support φ ⊆ Icc (-1) 1)
    (hbd : ∀ x, |φ x| ≤ 1) (h0 : φ 0 = 1) (hg : Integrable (fun x => (φ 0 - φ x) / x ^ 2)) :
    2 ≤ ∫ x, (φ 0 - φ x) / x ^ 2 := by
  rw [g_double hev]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun x => (φ 0 - φ x) / x ^ 2 := by
    refine Filter.Eventually.of_forall fun x => ?_
    have := (abs_le.1 (hbd x)).2
    exact div_nonneg (by linarith) (by positivity)
  have hmono := setIntegral_mono_set (s := Ioi (1:ℝ)) (t := Ioi (0:ℝ)) hg.integrableOn hnn
    (Filter.Eventually.of_forall (fun x (hx : x ∈ Ioi (1:ℝ)) => show (0:ℝ) < x from lt_trans zero_lt_one (show (1:ℝ) < x from hx)))
  have hcongr : ∫ x in Ioi (1:ℝ), (φ 0 - φ x) / x ^ 2 = ∫ x in Ioi (1:ℝ), 1 / x ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx1 : (1:ℝ) < x := hx
    have : φ x = 0 := by
      by_contra h
      have := hs h
      simp only [mem_Icc] at this
      linarith [this.2]
    rw [this, h0]
    ring
  rw [hcongr, (tail_int zero_lt_one).2] at hmono
  linarith

lemma g_upper {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hev : ∀ x, φ (-x) = φ x)
    (hone : ∀ x, |x| ≤ r → φ x = 1) (hnn : ∀ x, 0 ≤ φ x) (hg : Integrable (fun x => (φ 0 - φ x) / x ^ 2)) :
    ∫ x, (φ 0 - φ x) / x ^ 2 ≤ 2 / r := by
  rw [g_double hev]
  have h0 : φ 0 = 1 := hone 0 (by simpa using hr.le)
  have hmeas : MeasurableSet (Ioi r) := measurableSet_Ioi
  have hk : Integrable ((Ioi r).indicator (fun x : ℝ => 1 / x ^ 2)) :=
    (tail_int hr).1.integrable_indicator hmeas
  have hle := setIntegral_mono_on hg.integrableOn hk.integrableOn (measurableSet_Ioi (a := (0:ℝ)))
    (f := fun x => (φ 0 - φ x) / x ^ 2) (g := (Ioi r).indicator (fun x : ℝ => 1 / x ^ 2)) (by
      intro x hx
      have hx0 : (0:ℝ) < x := hx
      by_cases hxr : x ≤ r
      · rw [Set.indicator_of_notMem (by simpa using hxr), hone x (by rw [abs_of_pos hx0]; exact hxr), h0]
        simp
      · rw [Set.indicator_of_mem (by simpa using hxr)]
        have := hnn x
        rw [h0]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  rw [setIntegral_indicator hmeas, Ioi_inter_Ioi, sup_eq_right.2 hr.le, (tail_int hr).2] at hle
  have : 2 * ∫ x in Ioi (0:ℝ), (φ 0 - φ x) / x ^ 2 ≤ 2 * (1 / r) := by linarith
  calc _ ≤ 2 * (1 / r) := this
    _ = 2 / r := by ring

open scoped ContDiff in
lemma witness {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ φ : ℝ → ℝ, OMA.S_mo_483068.Admissible φ ∧ (∀ x, |x| ≤ r → φ x = 1) ∧ (∀ x, 0 ≤ φ x) := by
  let b : ContDiffBump (0:ℝ) := ⟨r, 1, hr0, hr1⟩
  have hcs : HasCompactSupport (fun x : ℝ => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero
  have hcd : ContDiff ℝ ∞ (fun x : ℝ => (b x : ℂ)) := Complex.ofRealCLM.contDiff.comp b.contDiff
  let S : SchwartzMap ℝ ℂ := hcs.toSchwartzMap hcd
  have hT : Integrable (((𝓕 S : SchwartzMap ℝ ℂ)) : ℝ → ℂ) := SchwartzMap.integrable _
  have hT1 : Integrable (fun t : ℝ => (t : ℂ) * ((𝓕 S : SchwartzMap ℝ ℂ) : ℝ → ℂ) t) := by
    refine Integrable.mono' ((𝓕 S : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1) ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => (t : ℂ)).aestronglyMeasurable.mul
        (𝓕 S : SchwartzMap ℝ ℂ).continuous.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [norm_mul, Complex.norm_real, pow_one]
  refine ⟨b, ⟨b.continuous, b.neg, ?_, fun x => abs_le.2 ⟨by linarith [b.nonneg (x := x)], b.le_one⟩,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self hr0.le), hT, hT1⟩,
    fun x hx => b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hx),
    fun x => b.nonneg⟩
  rw [b.support_eq]
  intro x hx
  have : |x| < 1 := by simpa [Metric.mem_ball] using hx
  exact ⟨by linarith [(abs_lt.1 this).1], by linarith [(abs_lt.1 this).2]⟩

open OMA.S_mo_483068 in
theorem OMA.solution : type_of% @OMA.S_mo_483068.main := by
  refine ⟨?_, ?_⟩
  · rintro φ ⟨hc, hev, hs, hbd, h0, hint, hint1⟩
    obtain ⟨hg, hI⟩ := master hc hev hs hint hint1
    have := g_lower hev hs hbd h0 hg
    rw [hI] at this
    have hpi : 0 < Real.pi ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · intro ε hε
    have hpi : 0 < Real.pi ^ 2 := by positivity
    set r : ℝ := 1 / (1 + Real.pi ^ 2 * ε) with hr
    have hpos : 0 < 1 + Real.pi ^ 2 * ε := by positivity
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := by
      rw [hr, div_lt_one hpos]
      nlinarith [mul_pos hpi hε]
    obtain ⟨φ, hadm, hone, hnn⟩ := witness hr0 hr1
    refine ⟨φ, hadm, ?_⟩
    obtain ⟨hc, hev, hs, hbd, h0, hint, hint1⟩ := hadm
    obtain ⟨hg, hI⟩ := master hc hev hs hint hint1
    have hup := g_upper hr0 hev hone hnn hg
    rw [hI] at hup
    have e : 2 / r = 2 * (1 + Real.pi ^ 2 * ε) := by
      rw [hr]
      field_simp
    rw [e] at hup
    have hpi' : 0 < 4 * Real.pi ^ 2 := by positivity
    have : ∫ t in Ioi (0 : ℝ), t * (𝓕 (fun x => (φ x : ℂ)) t).re
        ≤ (2 * (1 + Real.pi ^ 2 * ε)) / (4 * Real.pi ^ 2) := by
      rw [le_div_iff₀ hpi']
      linarith
    have e2 : (2 * (1 + Real.pi ^ 2 * ε)) / (4 * Real.pi ^ 2) = 1 / (2 * Real.pi ^ 2) + ε / 2 := by
      field_simp
      ring
    rw [e2] at this
    linarith
