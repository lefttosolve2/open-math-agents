import OMAReductions.R_Gilbreath_gilbreath_conjecture_R3_H2_R1_H2_R1
import Mathlib
section U63Fsec
open MeasureTheory Set Complex FourierTransform Real
namespace U63F
noncomputable def tri (a u : ℝ) : ℝ := max 0 (1 - |u| / a)
noncomputable def fejer (a t : ℝ) : ℝ := a * Real.sinc (a * t / 2) ^ 2
lemma continuous_tri (a : ℝ) : Continuous (tri a) := by
  unfold tri; fun_prop
lemma tri_eq_zero {a u : ℝ} (ha : 0 < a) (hu : a ≤ |u|) : tri a u = 0 := by
  unfold tri
  have : 1 ≤ |u| / a := by rw [le_div_iff₀ ha]; linarith
  exact max_eq_left (by linarith)
lemma tri_of_nonneg {a u : ℝ} (ha : 0 < a) (h0 : 0 ≤ u) (h1 : u ≤ a) :
    tri a u = 1 - u / a := by
  unfold tri
  rw [abs_of_nonneg h0]
  have : u / a ≤ 1 := by rw [div_le_one ha]; exact h1
  exact max_eq_right (by linarith)
lemma tri_neg (a u : ℝ) : tri a (-u) = tri a u := by simp [tri]
lemma cos_integral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ u in (0 : ℝ)..a, 2 * (1 - u / a) * Real.cos (u * t) = fejer a t := by
  unfold fejer
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [mul_zero, Real.cos_zero, mul_one, zero_div, Real.sinc_zero, one_pow]
    have hd : ∀ x ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun u : ℝ => 2 * (u - u ^ 2 / (2 * a))) (2 * (1 - x / a)) x := by
      intro x _
      have := (((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const (2 * a)))).const_mul 2
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      apply Continuous.intervalIntegrable; fun_prop)]
    field_simp; ring
  · have hd : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt
        (fun u : ℝ => 2 * ((1 - u / a) * Real.sin (u * t) / t - Real.cos (u * t) / (a * t ^ 2)))
        (2 * (1 - x / a) * Real.cos (x * t)) x := by
      intro x _
      have hs : HasDerivAt (fun u : ℝ => Real.sin (u * t)) (Real.cos (x * t) * t) x := by
        simpa using ((hasDerivAt_id x).mul_const t).sin
      have hc : HasDerivAt (fun u : ℝ => Real.cos (u * t)) (-Real.sin (x * t) * t) x := by
        simpa using ((hasDerivAt_id x).mul_const t).cos
      have hl : HasDerivAt (fun u : ℝ => 1 - u / a) (-(1 / a)) x := by
        simpa using ((hasDerivAt_id x).div_const a).const_sub 1
      have := (((hl.mul hs).div_const t).sub (hc.div_const (a * t ^ 2))).const_mul 2
      refine this.congr_deriv ?_
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      apply Continuous.intervalIntegrable; fun_prop)]
    have hy : a * t / 2 ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero hy]
    have hcos : Real.cos (a * t) = 1 - 2 * Real.sin (a * t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (a * t / 2)
      rw [show 2 * (a * t / 2) = a * t by ring] at h2
      rw [h2]
      linear_combination 2 * Real.sin_sq_add_cos_sq (a * t / 2)
    simp only [div_self ha.ne', sub_self, zero_mul, zero_div, zero_sub, mul_zero,
      Real.sin_zero, Real.cos_zero]
    rw [hcos]
    field_simp
    ring
theorem fourier_tri {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ u : ℝ, (tri a u : ℂ) * cexp (↑u * ↑t * I) = (fejer a t : ℂ) := by
  set f : ℝ → ℂ := fun u => (tri a u : ℂ) * cexp (↑u * ↑t * I) with hf
  have hfc : Continuous f := by
    rw [hf]; have := continuous_tri a; fun_prop
  have hsupp : ∀ u, u ∉ Ioc (-a) a → f u = 0 := by
    intro u hu
    have : a ≤ |u| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hf, tri_eq_zero ha this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
  have hneg : ∫ u in (-a)..0, f u = ∫ u in (0 : ℝ)..a, f (-u) := by
    rw [intervalIntegral.integral_comp_neg (f := f), neg_zero]
  rw [hneg, ← intervalIntegral.integral_add (by
      apply Continuous.intervalIntegrable; fun_prop) (hfc.intervalIntegrable _ _)]
  have hpt : ∀ u ∈ uIcc (0 : ℝ) a, f (-u) + f u
      = ((2 * (1 - u / a) * Real.cos (u * t) : ℝ) : ℂ) := by
    intro u hu
    rw [uIcc_of_le ha.le] at hu
    simp only [hf, tri_neg, tri_of_nonneg ha hu.1 hu.2]
    have e1 : cexp (↑(-u) * ↑t * I) = cexp ((-(↑u * ↑t)) * I) := by push_cast; ring_nf
    have e2 : cexp (↑u * ↑t * I) = cexp ((↑u * ↑t) * I) := rfl
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal, cos_integral ha]
theorem fourier_tri_shift {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    ∫ u : ℝ, (tri a (u - c) : ℂ) * cexp (↑u * ↑t * I)
      = cexp (↑c * ↑t * I) * (fejer a t : ℂ) := by
  set h : ℝ → ℂ := fun v => (tri a v : ℂ) * cexp ((↑v + ↑c) * ↑t * I) with hh
  calc ∫ u : ℝ, (tri a (u - c) : ℂ) * cexp (↑u * ↑t * I) = ∫ u : ℝ, h (u - c) := by
        congr 1; ext u; simp [hh]
    _ = ∫ v : ℝ, h v := integral_sub_right_eq_self h c
    _ = ∫ v : ℝ, cexp (↑c * ↑t * I) * ((tri a v : ℂ) * cexp (↑v * ↑t * I)) := by
        congr 1; ext v
        simp only [hh]
        rw [show ((↑v + ↑c) * ↑t * I : ℂ) = ↑c * ↑t * I + ↑v * ↑t * I by ring, Complex.exp_add]
        ring
    _ = _ := by rw [integral_const_mul, fourier_tri ha t]
lemma fejer_nonneg {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 ≤ fejer a t := by
  unfold fejer; positivity
lemma fejer_le {a : ℝ} (ha : 0 < a) (t : ℝ) : fejer a t ≤ a := by
  unfold fejer
  have : Real.sinc (a * t / 2) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sinc_le_one _
  nlinarith
lemma fejer_mul_sq_le {a : ℝ} (ha : 0 < a) (t : ℝ) : fejer a t * t ^ 2 ≤ 4 / a := by
  unfold fejer
  rcases eq_or_ne t 0 with rfl | ht
  · simp; positivity
  · have hy : a * t / 2 ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero hy]
    have h1 : Real.sin (a * t / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have e : a * (Real.sin (a * t / 2) / (a * t / 2)) ^ 2 * t ^ 2
        = 4 * Real.sin (a * t / 2) ^ 2 / a := by
      field_simp
      ring
    rw [e]
    gcongr
    linarith
lemma fejer_decay {a : ℝ} (ha : 0 < a) (t : ℝ) :
    fejer a t ≤ (a + 4 / a) * (1 + t ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [fejer_le ha t, fejer_mul_sq_le ha t]
lemma fejer_neg (a t : ℝ) : fejer a (-t) = fejer a t := by
  unfold fejer
  rw [show a * -t / 2 = -(a * t / 2) by ring, Real.sinc_neg]
lemma continuous_fejer (a : ℝ) : Continuous (fejer a) := by
  unfold fejer
  have := Real.continuous_sinc
  fun_prop
lemma integrable_fejer {a : ℝ} (ha : 0 < a) : Integrable (fejer a) := by
  refine (integrable_inv_one_add_sq.const_mul (a + 4 / a)).mono'
    (continuous_fejer a).aestronglyMeasurable (ae_of_all _ (fun t => ?_))
  rw [Real.norm_of_nonneg (fejer_nonneg ha t)]
  exact fejer_decay ha t
lemma integral_tri {a : ℝ} (ha : 0 < a) : ∫ u : ℝ, tri a u = a := by
  have h := fourier_tri ha 0
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [integral_complex_ofReal] at h
  have h2 : fejer a 0 = a := by simp [fejer]
  rw [h2] at h
  exact_mod_cast h
theorem fourier_tri_mathlib {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun u : ℝ => (tri a u : ℂ)) w = (fejer a (2 * π * w) : ℂ) := by
  rw [fourier_real_eq_integral_exp_smul, ← fejer_neg, ← fourier_tri ha]
  congr 1; ext v
  rw [smul_eq_mul, mul_comm]
  congr 2; push_cast; ring
theorem fejer_inversion {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ t : ℝ, (fejer a t : ℂ) * cexp (↑u * ↑t * I) = ((2 * π * tri a u : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun u : ℝ => (tri a u : ℂ) with hf
  have hfc : Continuous f := by rw [hf]; have := continuous_tri a; fun_prop
  have hfi : Integrable f := by
    refine Integrable.ofReal (𝕜 := ℂ) ?_
    refine (continuous_tri a).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (K := Icc (-a) a) isCompact_Icc (fun u hu => ?_)
    apply tri_eq_zero ha
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hFf : 𝓕 f = fun w : ℝ => (fejer a (2 * π * w) : ℂ) := by
    ext w; exact fourier_tri_mathlib ha w
  have hFi : Integrable (𝓕 f) := by
    rw [hFf]
    exact Integrable.ofReal (𝕜 := ℂ) (f := fun w : ℝ => fejer a (2 * π * w))
      ((integrable_fejer ha).comp_mul_left' (mul_ne_zero two_ne_zero pi_pos.ne'))
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hFi) u
  rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul, hFf] at hinv
  set h : ℝ → ℂ := fun t => (fejer a t : ℂ) * cexp (↑u * ↑t * I) with hh
  have key : ∫ w : ℝ, h (2 * π * w) = f u := by
    rw [← hinv]
    congr 1; ext w
    simp only [hh, smul_eq_mul]
    rw [mul_comm (cexp _)]
    congr 2; push_cast; ring
  rw [Measure.integral_comp_mul_left (fun t => h t) (2 * π),
    abs_of_pos (by positivity), Complex.real_smul] at key
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_pos.ne'
  rw [hf] at key
  push_cast at key ⊢
  field_simp at key
  rw [key]
theorem laplace_two_sided {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ u : ℝ, ((Real.exp (-a * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I)
      = ((2 * a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  have hR : ((-(a : ℂ) + t * I)).re < 0 := by simp [ha]
  have hL : 0 < ((a : ℂ) + t * I).re := by simp [ha]
  have eR : EqOn (fun u : ℝ => ((Real.exp (-a * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I))
      (fun u : ℝ => cexp ((-(a : ℂ) + t * I) * u)) (Ioi 0) := by
    intro u hu
    simp only [mem_Ioi] at hu
    simp only [abs_of_pos hu, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have eL : EqOn (fun u : ℝ => ((Real.exp (-a * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I))
      (fun u : ℝ => cexp (((a : ℂ) + t * I) * u)) (Iic 0) := by
    intro u hu
    simp only [mem_Iic] at hu
    simp only [abs_of_nonpos hu, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have iR : IntegrableOn (fun u : ℝ => ((Real.exp (-a * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I))
      (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hR 0).congr_fun eR.symm measurableSet_Ioi
  have iL : IntegrableOn (fun u : ℝ => ((Real.exp (-a * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I))
      (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hL 0).congr_fun eL.symm measurableSet_Iic
  rw [← intervalIntegral.integral_Iic_add_Ioi iL iR, setIntegral_congr_fun measurableSet_Ioi eR,
    setIntegral_congr_fun measurableSet_Iic eL, integral_exp_mul_complex_Ioi hR,
    integral_exp_mul_complex_Iic hL]
  have h1 : ((a : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (-(a : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((a : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by
    have : ((a : ℂ) ^ 2 + (t : ℂ) ^ 2) = (((a ^ 2 + t ^ 2 : ℝ)) : ℂ) := by push_cast; ring
    rw [this, ofReal_ne_zero]; positivity
  push_cast
  simp only [mul_zero, Complex.exp_zero]
  field_simp
  ring_nf
  simp only [I_sq]
  ring
lemma integrable_exp_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => Real.exp (-a * |u|)) := by
  have hR : IntegrableOn (fun u : ℝ => Real.exp (-a * |u|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) 0).congr_fun
      (fun u hu => by simp only [mem_Ioi] at hu; simp [abs_of_pos hu]) measurableSet_Ioi
  have hL : IntegrableOn (fun u : ℝ => Real.exp (-a * |u|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun u hu => by simp only [mem_Iic] at hu; simp [abs_of_nonpos hu]) measurableSet_Iic
  have := hL.union hR
  rwa [Iic_union_Ioi, integrableOn_univ] at this
lemma integrable_poisson {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => a / (a ^ 2 + t ^ 2)) := by
  have h := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')).const_mul (1 / a)
  refine h.congr (ae_of_all _ (fun t => ?_))
  have : 0 < a ^ 2 + t ^ 2 := by positivity
  simp only
  field_simp
lemma fourier_exp_abs {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun u : ℝ => ((Real.exp (-a * |u|) : ℝ) : ℂ)) w
      = ((2 * a / (a ^ 2 + (2 * π * w) ^ 2) : ℝ) : ℂ) := by
  rw [fourier_real_eq_integral_exp_smul]
  have := laplace_two_sided ha (-(2 * π * w))
  rw [show (-(2 * π * w)) ^ 2 = (2 * π * w) ^ 2 by ring] at this
  rw [← this]
  congr 1; ext v
  rw [smul_eq_mul, mul_comm]
  congr 2; push_cast; ring
theorem poisson_fourier {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ t : ℝ, ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * cexp (↑u * ↑t * I)
      = ((π * Real.exp (-a * |u|) : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun u : ℝ => ((Real.exp (-a * |u|) : ℝ) : ℂ) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hfi : Integrable f := (integrable_exp_abs ha).ofReal
  have hFf : 𝓕 f = fun w : ℝ => ((2 * a / (a ^ 2 + (2 * π * w) ^ 2) : ℝ) : ℂ) := by
    ext w; exact fourier_exp_abs ha w
  have hFi : Integrable (𝓕 f) := by
    rw [hFf]
    refine Integrable.ofReal (𝕜 := ℂ) (f := fun w : ℝ => 2 * a / (a ^ 2 + (2 * π * w) ^ 2)) ?_
    have h := ((integrable_poisson ha).comp_mul_left' (mul_ne_zero two_ne_zero pi_pos.ne')).const_mul 2
    refine h.congr (ae_of_all _ (fun w => ?_))
    dsimp only
    ring
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hFi) u
  rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul, hFf] at hinv
  set h : ℝ → ℂ := fun t => ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) * cexp (↑u * ↑t * I) with hh
  have key : ∫ w : ℝ, (2 : ℂ) * h (2 * π * w) = f u := by
    rw [← hinv]
    congr 1; ext w
    simp only [hh, smul_eq_mul]
    have : (0 : ℝ) < a ^ 2 + (2 * π * w) ^ 2 := by positivity
    rw [mul_comm (cexp _)]
    push_cast
    ring_nf
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => h t) (2 * π),
    abs_of_pos (by positivity), Complex.real_smul] at key
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_pos.ne'
  rw [hf] at key
  push_cast at key ⊢
  field_simp at key
  rw [key, neg_mul]
theorem B4 (g : ℝ → ℂ) (hg : Integrable g) {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    ∫ t : ℝ, (∫ u : ℝ, g u * cexp (↑u * ↑t * I)) * ((a / (a ^ 2 + (t - γ) ^ 2) : ℝ) : ℂ)
      = (π : ℂ) * ∫ u : ℝ, g u * ((Real.exp (-a * |u|) : ℝ) : ℂ) * cexp (↑γ * ↑u * I) := by
  have hint : Integrable (Function.uncurry fun (t u : ℝ) =>
      g u * cexp (↑u * ↑t * I) * ((a / (a ^ 2 + (t - γ) ^ 2) : ℝ) : ℂ))
      ((volume : Measure ℝ).prod volume) := by
    have hP : Integrable (fun t : ℝ => a / (a ^ 2 + (t - γ) ^ 2)) :=
      (integrable_poisson ha).comp_sub_right γ
    have hb := hP.mul_prod hg.norm
    refine hb.mono' ?_ (ae_of_all _ (fun p => le_of_eq ?_))
    · have hc : Continuous (fun t : ℝ => a / (a ^ 2 + (t - γ) ^ 2)) :=
        Continuous.div continuous_const (by fun_prop) (fun t => by positivity)
      refine ((hg.aestronglyMeasurable.comp_snd).mul
        (Continuous.aestronglyMeasurable (by fun_prop))).mul
        (Continuous.aestronglyMeasurable (Complex.continuous_ofReal.comp (hc.comp continuous_fst)))
    · change ‖g p.2 * cexp (↑p.2 * ↑p.1 * I) * ((a / (a ^ 2 + (p.1 - γ) ^ 2) : ℝ) : ℂ)‖ = _
      have : (0 : ℝ) < a ^ 2 + (p.1 - γ) ^ 2 := by positivity
      rw [norm_mul, norm_mul, show (↑p.2 * ↑p.1 * I : ℂ) = ↑(p.2 * p.1) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hint, ← integral_const_mul]
  congr 1; ext u
  have inner : ∫ t : ℝ, cexp (↑u * ↑t * I) * ((a / (a ^ 2 + (t - γ) ^ 2) : ℝ) : ℂ)
      = cexp (↑γ * ↑u * I) * ((π * Real.exp (-a * |u|) : ℝ) : ℂ) := by
    set F : ℝ → ℂ := fun x => cexp (↑γ * ↑u * I) *
      (((a / (a ^ 2 + x ^ 2) : ℝ) : ℂ) * cexp (↑u * ↑x * I)) with hF
    calc ∫ t : ℝ, cexp (↑u * ↑t * I) * ((a / (a ^ 2 + (t - γ) ^ 2) : ℝ) : ℂ)
        = ∫ t : ℝ, F (t - γ) := by
          congr 1; ext t
          have e : cexp (↑u * ↑t * I) = cexp (↑γ * ↑u * I) * cexp (↑u * ↑(t - γ) * I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          simp only [hF]
          rw [e]; ring
      _ = ∫ x : ℝ, F x := integral_sub_right_eq_self F γ
      _ = _ := by rw [integral_const_mul, poisson_fourier ha u]
  simp_rw [mul_assoc (g u)]
  rw [integral_const_mul, inner]
  push_cast
  ring
lemma re_inv_sub (σ t γ : ℝ) :
    (1 / ((σ : ℂ) + t * I - (1 / 2 + γ * I))).re
      = (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (t - γ) ^ 2) := by
  have : ((σ : ℂ) + t * I - (1 / 2 + γ * I)) = ((σ - 1 / 2 : ℝ) : ℂ) + ((t - γ : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, one_div, Complex.inv_re, Complex.normSq_add_mul_I]
  simp [sq]
theorem cauchy_conv {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    ∫ t : ℝ, (1 + t ^ 2)⁻¹ * (a / (a ^ 2 + (t - γ) ^ 2))
      = π * (1 + a) / ((1 + a) ^ 2 + γ ^ 2) := by
  set g : ℝ → ℂ := fun u => ((Real.exp (-1 * |u|) / 2 : ℝ) : ℂ) with hg
  have hgi : Integrable g := ((integrable_exp_abs one_pos).div_const 2).ofReal
  have hG : ∀ t : ℝ, ∫ u : ℝ, g u * cexp (↑u * ↑t * I) = (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro t
    have h := laplace_two_sided one_pos t
    have e : (fun u : ℝ => g u * cexp (↑u * ↑t * I))
        = fun u : ℝ => (1 / 2 : ℂ) * (((Real.exp (-1 * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I)) := by
      ext u; simp only [hg]; push_cast; ring
    rw [e, integral_const_mul, h]
    have : (0 : ℝ) < 1 + t ^ 2 := by positivity
    push_cast
    field_simp
  have h4 := B4 g hgi ha γ
  simp_rw [hG] at h4
  have e2 : (fun u : ℝ => g u * ((Real.exp (-a * |u|) : ℝ) : ℂ) * cexp (↑γ * ↑u * I))
      = fun u : ℝ => (1 / 2 : ℂ) *
          (((Real.exp (-(1 + a) * |u|) : ℝ) : ℂ) * cexp (↑u * ↑γ * I)) := by
    ext u
    simp only [hg]
    have : Real.exp (-1 * |u|) * Real.exp (-a * |u|) = Real.exp (-(1 + a) * |u|) := by
      rw [← Real.exp_add]; ring_nf
    rw [← this]
    push_cast
    ring_nf
  rw [e2, integral_const_mul, laplace_two_sided (by linarith) γ] at h4
  have h5 : ((∫ t : ℝ, (1 + t ^ 2)⁻¹ * (a / (a ^ 2 + (t - γ) ^ 2)) : ℝ) : ℂ)
      = ((π * (1 + a) / ((1 + a) ^ 2 + γ ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast at h4 ⊢
    rw [h4]
    have : ((1 + (a : ℂ)) ^ 2 + (γ : ℂ) ^ 2) ≠ 0 := by
      have e : ((1 + (a : ℂ)) ^ 2 + (γ : ℂ) ^ 2) = (((1 + a) ^ 2 + γ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, ofReal_ne_zero]; positivity
    field_simp
  exact_mod_cast h5
lemma cauchy_conv_le {a : ℝ} (ha : 0 < a) (γ : ℝ) :
    ∫ t : ℝ, (1 + t ^ 2)⁻¹ * (a / (a ^ 2 + (t - γ) ^ 2)) ≤ π * (1 + a) * (1 + γ ^ 2)⁻¹ := by
  rw [cauchy_conv ha γ, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith
theorem zero_sum_interchange {ι : Type*} [Countable ι] (γ : ι → ℝ)
    (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹) (G : ℝ → ℂ) (hGm : AEStronglyMeasurable G)
    (C : ℝ) (hG : ∀ t, ‖G t‖ ≤ C * (1 + t ^ 2)⁻¹) {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, ∑' i, G t * ((a / (a ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ)
      = ∑' i, ∫ t : ℝ, G t * ((a / (a ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hG 0); simpa using this
  have hP : ∀ i, Integrable (fun t : ℝ => a / (a ^ 2 + (t - γ i) ^ 2)) := fun i =>
    (integrable_poisson ha).comp_sub_right (γ i)
  have hPc : ∀ i, Continuous (fun t : ℝ => a / (a ^ 2 + (t - γ i) ^ 2)) := fun i =>
    Continuous.div continuous_const (by fun_prop) (fun t => by positivity)
  have hnorm : ∀ i t, ‖G t * ((a / (a ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ)‖
      = ‖G t‖ * (a / (a ^ 2 + (t - γ i) ^ 2)) := by
    intro i t
    have : (0 : ℝ) < a ^ 2 + (t - γ i) ^ 2 := by positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint : ∀ i, Integrable (fun t : ℝ => G t * ((a / (a ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ)) := by
    intro i
    refine ((hP i).const_mul C).mono'
      (hGm.mul (Complex.continuous_ofReal.comp (hPc i)).aestronglyMeasurable)
      (ae_of_all _ (fun t => ?_))
    rw [hnorm]
    have h1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have h2 : 0 ≤ a / (a ^ 2 + (t - γ i) ^ 2) := by positivity
    have h3 : ‖G t‖ ≤ C := (hG t).trans (by nlinarith)
    exact mul_le_mul_of_nonneg_right h3 h2
  have hdom : ∀ i, Integrable (fun t : ℝ => C * ((1 + t ^ 2)⁻¹ * (a / (a ^ 2 + (t - γ i) ^ 2)))) := by
    intro i
    have hq : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun t => by positivity)
    refine ((hP i).const_mul C).mono' (Continuous.aestronglyMeasurable (by
      have := hPc i; fun_prop)) (ae_of_all _ (fun t => ?_))
    have h1 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have h2 : 0 ≤ a / (a ^ 2 + (t - γ i) ^ 2) := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    nlinarith
  have hsum : Summable fun i => ∫ t : ℝ, ‖G t * ((a / (a ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg (fun t => norm_nonneg _))
      (fun i => ?_) (hγ.mul_left (C * (π * (1 + a))))
    calc ∫ t : ℝ, ‖G t * ((a / (a ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ)‖
        ≤ ∫ t : ℝ, C * ((1 + t ^ 2)⁻¹ * (a / (a ^ 2 + (t - γ i) ^ 2))) := by
          refine integral_mono (hint i).norm (hdom i) (fun t => ?_)
          simp only
          rw [hnorm]
          have h2 : 0 ≤ a / (a ^ 2 + (t - γ i) ^ 2) := by positivity
          calc ‖G t‖ * (a / (a ^ 2 + (t - γ i) ^ 2))
              ≤ C * (1 + t ^ 2)⁻¹ * (a / (a ^ 2 + (t - γ i) ^ 2)) :=
                mul_le_mul_of_nonneg_right (hG t) h2
            _ = _ := by ring
      _ = C * ∫ t : ℝ, (1 + t ^ 2)⁻¹ * (a / (a ^ 2 + (t - γ i) ^ 2)) := integral_const_mul _ _
      _ ≤ C * (π * (1 + a) * (1 + γ i ^ 2)⁻¹) := by
          gcongr; exact cauchy_conv_le ha (γ i)
      _ = C * (π * (1 + a)) * (1 + γ i ^ 2)⁻¹ := by ring
  exact (integral_tsum_of_summable_integral_norm hint hsum).symm
theorem fourier_even {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) (hgc : Continuous g)
    (hge : ∀ u, g (-u) = g u) (hgz : ∀ u, a ≤ |u| → g u = 0) (t : ℝ) :
    ∫ u : ℝ, (g u : ℂ) * cexp (↑u * ↑t * I)
      = ((∫ u in (0 : ℝ)..a, 2 * g u * Real.cos (u * t) : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun u => (g u : ℂ) * cexp (↑u * ↑t * I) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hsupp : ∀ u, u ∉ Ioc (-a) a → f u = 0 := by
    intro u hu
    have : a ≤ |u| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
      rcases hu with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [hf, hgz u this]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
  have hneg : ∫ u in (-a)..0, f u = ∫ u in (0 : ℝ)..a, f (-u) := by
    rw [intervalIntegral.integral_comp_neg (f := f), neg_zero]
  rw [hneg, ← intervalIntegral.integral_add (by
      apply Continuous.intervalIntegrable; fun_prop) (hfc.intervalIntegrable _ _)]
  have hpt : ∀ u ∈ uIcc (0 : ℝ) a, f (-u) + f u
      = ((2 * g u * Real.cos (u * t) : ℝ) : ℂ) := by
    intro u _
    simp only [hf, hge]
    have e1 : cexp (↑(-u) * ↑t * I) = cexp ((-(↑u * ↑t)) * I) := by push_cast; ring_nf
    have e2 : cexp (↑u * ↑t * I) = cexp ((↑u * ↑t) * I) := rfl
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal]
lemma ibp_cos (h h1 h2 : ℝ → ℝ) (hd : ∀ x, HasDerivAt h (h1 x) x)
    (hd1 : ∀ x, HasDerivAt h1 (h2 x) x) (hc2 : Continuous h2) (a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∫ x in (0 : ℝ)..a, h x * Real.cos (x * t)
      = (h a * Real.sin (a * t) / t + h1 a * Real.cos (a * t) / t ^ 2 - h1 0 / t ^ 2)
        - (∫ x in (0 : ℝ)..a, h2 x * Real.cos (x * t)) / t ^ 2 := by
  have hc : Continuous h := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  have hF : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt
      (fun x => h x * Real.sin (x * t) / t + h1 x * Real.cos (x * t) / t ^ 2)
      (h x * Real.cos (x * t) + h2 x * Real.cos (x * t) / t ^ 2) x := by
    intro x _
    have hs : HasDerivAt (fun u : ℝ => Real.sin (u * t)) (Real.cos (x * t) * t) x := by
      simpa using ((hasDerivAt_id x).mul_const t).sin
    have hco : HasDerivAt (fun u : ℝ => Real.cos (u * t)) (-Real.sin (x * t) * t) x := by
      simpa using ((hasDerivAt_id x).mul_const t).cos
    refine ((((hd x).mul hs).div_const t).add (((hd1 x).mul hco).div_const (t ^ 2))).congr_deriv ?_
    field_simp
    ring
  have hi1 : IntervalIntegrable (fun x => h x * Real.cos (x * t)) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun x => h2 x * Real.cos (x * t) / t ^ 2) volume 0 a := by
    apply Continuous.intervalIntegrable; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at this
  simp only [zero_mul, Real.sin_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
    zero_add] at this
  linear_combination this
theorem decay_even {a : ℝ} (ha : 0 < a) (g h h1 h2 : ℝ → ℝ) (hgc : Continuous g)
    (hge : ∀ u, g (-u) = g u) (hgz : ∀ u, a ≤ |u| → g u = 0) (hgh : ∀ u ∈ Icc 0 a, g u = h u)
    (hd : ∀ x, HasDerivAt h (h1 x) x) (hd1 : ∀ x, HasDerivAt h1 (h2 x) x)
    (hc2 : Continuous h2) :
    ∃ C, ∀ t : ℝ, ‖∫ u : ℝ, (g u : ℂ) * cexp (↑u * ↑t * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgc.continuousOn (s := Icc 0 a))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc2.continuousOn (s := Icc 0 a))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_refl _, ha.le⟩)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 ⟨le_refl _, ha.le⟩)
  have hha : h a = 0 := by
    rw [← hgh a ⟨ha.le, le_refl _⟩]; exact hgz a (by rw [abs_of_pos ha])
  refine ⟨2 * S * a + 2 * (|h1 a| + |h1 0| + M * a), fun t => ?_⟩
  rw [fourier_even ha g hgc hge hgz, Complex.norm_real, Real.norm_eq_abs]
  set J := ∫ u in (0 : ℝ)..a, 2 * g u * Real.cos (u * t) with hJ
  have hIoc : ∀ x ∈ uIoc (0 : ℝ) a, x ∈ Icc 0 a := by
    intro x hx; rw [uIoc_of_le ha.le] at hx; exact Ioc_subset_Icc_self hx
  have c1 : |J| ≤ 2 * S * a := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := 2 * S)
      (f := fun u => 2 * g u * Real.cos (u * t)) (fun x hx => by
        have h1 := hS x (hIoc x hx)
        rw [Real.norm_eq_abs] at h1 ⊢
        rw [abs_mul, abs_mul, abs_two]
        have := Real.abs_cos_le_one (x * t)
        nlinarith [abs_nonneg (g x)])
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ha] at this
    exact this
  have c2 : |J| * t ^ 2 ≤ 2 * (|h1 a| + |h1 0| + M * a) := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    have hJ' : J = 2 * ∫ x in (0 : ℝ)..a, h x * Real.cos (x * t) := by
      rw [hJ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le ha.le] at hx
      simp only [hgh x hx]; ring
    have hK : |∫ x in (0 : ℝ)..a, h2 x * Real.cos (x * t)| ≤ M * a := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := M)
        (f := fun x => h2 x * Real.cos (x * t)) (fun x hx => by
          have h1 := hM x (hIoc x hx)
          rw [Real.norm_eq_abs] at h1 ⊢
          rw [abs_mul]
          have := Real.abs_cos_le_one (x * t)
          nlinarith [abs_nonneg (h2 x)])
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos ha] at this
      exact this
    rw [hJ', ibp_cos h h1 h2 hd hd1 hc2 a ht, hha]
    have ht2 : 0 < t ^ 2 := by positivity
    have e : |2 * (0 * Real.sin (a * t) / t + h1 a * Real.cos (a * t) / t ^ 2 - h1 0 / t ^ 2 -
        (∫ x in (0 : ℝ)..a, h2 x * Real.cos (x * t)) / t ^ 2)| * t ^ 2
        = 2 * |h1 a * Real.cos (a * t) - h1 0 - ∫ x in (0 : ℝ)..a, h2 x * Real.cos (x * t)| := by
      rw [show 2 * (0 * Real.sin (a * t) / t + h1 a * Real.cos (a * t) / t ^ 2 - h1 0 / t ^ 2 -
        (∫ x in (0 : ℝ)..a, h2 x * Real.cos (x * t)) / t ^ 2)
        = 2 * (h1 a * Real.cos (a * t) - h1 0 - ∫ x in (0 : ℝ)..a, h2 x * Real.cos (x * t))
          / t ^ 2 by field_simp; ring]
      rw [abs_div, abs_mul, abs_two, abs_of_pos ht2]
      field_simp
    rw [e]
    have hca : |h1 a * Real.cos (a * t)| ≤ |h1 a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have := abs_sub (h1 a * Real.cos (a * t) - h1 0) (∫ x in (0 : ℝ)..a, h2 x * Real.cos (x * t))
    have := abs_sub (h1 a * Real.cos (a * t)) (h1 0)
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg J]
lemma integrable_of_supp {a : ℝ} (g : ℝ → ℝ) (hgc : Continuous g)
    (hgz : ∀ u, a ≤ |u| → g u = 0) : Integrable g := by
  refine hgc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := Icc (-a) a) isCompact_Icc (fun u hu => ?_)
  apply hgz
  simp only [mem_Icc, not_and_or, not_le] at hu
  rw [le_abs]
  rcases hu with h | h
  · right; linarith
  · left; linarith
lemma continuous_fourier_even {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) (hgc : Continuous g)
    (hge : ∀ u, g (-u) = g u) (hgz : ∀ u, a ≤ |u| → g u = 0) :
    Continuous (fun t : ℝ => ∫ u : ℝ, (g u : ℂ) * cexp (↑u * ↑t * I)) := by
  have e : (fun t : ℝ => ∫ u : ℝ, (g u : ℂ) * cexp (↑u * ↑t * I))
      = fun t : ℝ => ((∫ u in (0 : ℝ)..a, 2 * g u * Real.cos (u * t) : ℝ) : ℂ) := by
    ext t; exact fourier_even ha g hgc hge hgz t
  rw [e]
  refine Complex.continuous_ofReal.comp ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t u => 2 * g u * Real.cos (u * t)) (by fun_prop) 0 a
theorem decay_tri_exp {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C, ∀ t : ℝ, ‖∫ u : ℝ, ((tri a u * Real.exp (b * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I)‖
      ≤ C * (1 + t ^ 2)⁻¹ := by
  have he : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Real.exp (b * u)) (Real.exp (b * x) * b) x := by
    intro x; simpa using ((hasDerivAt_id x).const_mul b).exp
  have hl : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 1 - u / a) (-(1 / a)) x := by
    intro x; simpa using ((hasDerivAt_id x).div_const a).const_sub 1
  refine decay_even ha (fun u => tri a u * Real.exp (b * |u|))
    (fun u => (1 - u / a) * Real.exp (b * u))
    (fun u => -(1 / a) * Real.exp (b * u) + (1 - u / a) * (Real.exp (b * u) * b))
    (fun u => -(1 / a) * (Real.exp (b * u) * b) +
      (-(1 / a) * (Real.exp (b * u) * b) + (1 - u / a) * (Real.exp (b * u) * b * b)))
    (by have := continuous_tri a; fun_prop)
    (fun u => by simp only [tri_neg, abs_neg])
    (fun u hu => by simp only [tri_eq_zero ha hu, zero_mul])
    (fun u hu => by simp only [tri_of_nonneg ha hu.1 hu.2, abs_of_nonneg hu.1])
    (fun x => (hl x).mul (he x))
    (fun x => ((he x).const_mul (-(1 / a))).add ((hl x).mul ((he x).mul_const b)))
    (by fun_prop)
theorem zero_term_tri {ι : Type*} [Countable ι] (γ : ι → ℝ)
    (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, ∑' i, (∫ u : ℝ, ((tri a u * Real.exp (b * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I))
        * ((b / (b ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ)
      = (π : ℂ) * ∑' i, (fejer a (γ i) : ℂ) := by
  set g : ℝ → ℝ := fun u => tri a u * Real.exp (b * |u|) with hg
  have hgc : Continuous g := by rw [hg]; have := continuous_tri a; fun_prop
  have hge : ∀ u, g (-u) = g u := fun u => by simp only [hg, tri_neg, abs_neg]
  have hgz : ∀ u, a ≤ |u| → g u = 0 := fun u hu => by simp only [hg, tri_eq_zero ha hu, zero_mul]
  obtain ⟨C, hC⟩ := decay_tri_exp ha b
  rw [zero_sum_interchange γ hγ _ (continuous_fourier_even ha g hgc hge hgz).aestronglyMeasurable
    C hC hb, ← tsum_mul_left]
  congr 1; ext i
  rw [B4 (fun u => (g u : ℂ)) (integrable_of_supp g hgc hgz).ofReal hb (γ i), ← fourier_tri ha]
  congr 2; ext u
  simp only [hg]
  have : Real.exp (b * |u|) * Real.exp (-b * |u|) = 1 := by
    rw [← Real.exp_add]; simp
  rw [show (↑u * ↑(γ i) * I : ℂ) = ↑(γ i) * ↑u * I by ring]
  congr 1
  rw [Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_mul, this, Complex.ofReal_one, mul_one]
noncomputable def FT (g : ℝ → ℝ) (t : ℝ) : ℂ := ∫ u : ℝ, (g u : ℂ) * cexp (↑u * ↑t * I)
lemma integrable_tsum_fun {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ}
    (hF : ∀ i, Integrable (F i)) (hc : ∀ i, Continuous (F i))
    (hs : Summable fun i => ∫ t, ‖F i t‖) (hpt : ∀ t, Summable fun i => ‖F i t‖) :
    Integrable (fun t => ∑' i, F i t) := by
  refine ⟨?_, ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset ι))
      (f := fun s t => ∑ i ∈ s, F i t)
      (fun s => (continuous_finsetSum s (fun i _ => hc i)).aestronglyMeasurable)
      (ae_of_all _ (fun t => (hpt t).of_norm.hasSum))
  · rw [hasFiniteIntegral_iff_enorm]
    calc ∫⁻ t, ‖∑' i, F i t‖ₑ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ :=
          lintegral_mono (fun t => enorm_tsum_le_tsum_enorm)
      _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum (fun i => (hF i).aestronglyMeasurable.enorm)
      _ = ∑' i, ENNReal.ofReal (∫ t, ‖F i t‖) := by
          congr 1; ext i; rw [ofReal_integral_norm_eq_lintegral_enorm (hF i)]
      _ = ENNReal.ofReal (∑' i, ∫ t, ‖F i t‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (fun t => norm_nonneg _)) hs).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
section Even
variable {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hgc : Continuous g) (hge : ∀ u, g (-u) = g u)
  (hgz : ∀ u, a ≤ |u| → g u = 0)
include ha hgc hge hgz
lemma FT_neg (t : ℝ) : FT g (-t) = FT g t := by
  unfold FT
  rw [fourier_even ha g hgc hge hgz, fourier_even ha g hgc hge hgz]
  congr 2; ext u
  rw [mul_neg, Real.cos_neg]
lemma continuous_FT : Continuous (FT g) := continuous_fourier_even ha g hgc hge hgz
lemma integrable_FT {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) :
    Integrable (FT g) :=
  (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_FT ha hgc hge hgz).aestronglyMeasurable (ae_of_all _ hdec)
lemma integrable_FT_mul {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹)
    {φ : ℝ → ℂ} (hφ : Continuous φ) {B : ℝ} (hB : ∀ t, ‖φ t‖ ≤ B) :
    Integrable (fun t => FT g t * φ t) := by
  refine ((integrable_FT ha hgc hge hgz hdec).norm.mul_const B).mono'
    ((continuous_FT ha hgc hge hgz).mul hφ).aestronglyMeasurable (ae_of_all _ (fun t => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
theorem inversion_even {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) (v : ℝ) :
    ∫ t : ℝ, FT g t * cexp (↑v * ↑t * I) = ((2 * π * g v : ℝ) : ℂ) := by
  set f : ℝ → ℂ := fun u : ℝ => (g u : ℂ) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hfi : Integrable f := (integrable_of_supp g hgc hgz).ofReal
  have hFf : 𝓕 f = fun w : ℝ => FT g (2 * π * w) := by
    ext w
    rw [fourier_real_eq_integral_exp_smul, ← FT_neg ha hgc hge hgz]
    unfold FT
    congr 1; ext u
    rw [smul_eq_mul, mul_comm]
    congr 2; push_cast; ring
  have hFi : Integrable (𝓕 f) := by
    rw [hFf]
    exact (integrable_FT ha hgc hge hgz hdec).comp_mul_left' (mul_ne_zero two_ne_zero pi_pos.ne')
  have hinv := congrFun (hfc.fourierInv_fourier_eq hfi hFi) v
  rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul, hFf] at hinv
  set h : ℝ → ℂ := fun t => FT g t * cexp (↑v * ↑t * I) with hh
  have key : ∫ w : ℝ, h (2 * π * w) = f v := by
    rw [← hinv]
    congr 1; ext w
    simp only [hh, smul_eq_mul]
    rw [mul_comm (cexp _)]
    congr 2; push_cast; ring
  rw [Measure.integral_comp_mul_left (fun t => h t) (2 * π),
    abs_of_pos (by positivity), Complex.real_smul] at key
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_pos.ne'
  rw [hf] at key
  push_cast at key ⊢
  field_simp at key
  rw [key]
end Even
lemma summable_vonMangoldt_div_sq :
    Summable fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
  refine h.congr (fun n => ?_)
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [hn, if_false, Complex.norm_real, Real.norm_of_nonneg
      ArithmeticFunction.vonMangoldt_nonneg]
    norm_num
lemma integral_poisson {a : ℝ} (ha : 0 < a) : ∫ t : ℝ, a / (a ^ 2 + t ^ 2) = π := by
  have h := poisson_fourier ha 0
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, abs_zero, mul_zero,
    Real.exp_zero] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h
noncomputable def tau (k : ℕ) (t : ℝ) : ℝ :=
  1 / (2 * ((k : ℝ) + 1)) - (2 * (k : ℝ) + 4) / ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2)
lemma tau_eq (k : ℕ) (t : ℝ) : tau k t = (2 * (2 * (k : ℝ) + 4) + t ^ 2) /
    (2 * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2)) := by
  unfold tau
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (2 * (k : ℝ) + 4) ^ 2 + t ^ 2 := by positivity
  field_simp
  ring
lemma tau_nonneg (k : ℕ) (t : ℝ) : 0 ≤ tau k t := by
  rw [tau_eq]; positivity
lemma continuous_tau (k : ℕ) : Continuous (tau k) := by
  unfold tau
  exact continuous_const.sub (Continuous.div continuous_const (by fun_prop)
    (fun t => by positivity))
lemma tau_bound (k : ℕ) (t : ℝ) : (1 + t ^ 2)⁻¹ * tau k t ≤
    (1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 4))) * (1 + t ^ 2)⁻¹ +
    (1 / (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 4))) *
      ((2 * (k : ℝ) + 4) / ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2)) := by
  rw [tau_eq]
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hA : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
  have hD : (0 : ℝ) < (2 * (k : ℝ) + 4) ^ 2 + t ^ 2 := by positivity
  have hE : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [← sub_nonneg]
  have e : (1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 4))) * (1 + t ^ 2)⁻¹ +
      (1 / (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 4))) *
        ((2 * (k : ℝ) + 4) / ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2)) -
      (1 + t ^ 2)⁻¹ * ((2 * (2 * (k : ℝ) + 4) + t ^ 2) /
        (2 * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2)))
      = (2 * t ^ 2 + (2 * (k : ℝ) + 4)) /
        (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 4) * ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2) * (1 + t ^ 2)) := by
    field_simp
    ring
  rw [e]
  positivity
lemma tau_le (k : ℕ) (t : ℝ) : tau k t ≤ (1 + t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
  rw [tau_eq]
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hD : (0 : ℝ) < (2 * (k : ℝ) + 4) ^ 2 + t ^ 2 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have e : (1 + t ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) *
      (2 * ((k : ℝ) + 1) * ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2))
      = (1 + t ^ 2) * (2 * ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2)) / ((k : ℝ) + 1) := by
    field_simp
  rw [e, le_div_iff₀ hK]
  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), mul_nonneg hk (sq_nonneg t),
    mul_nonneg (mul_nonneg hk hk) (sq_nonneg t)]
lemma summable_inv_succ_sq : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine h.congr (fun k => ?_)
  push_cast
  ring
section Even3
variable {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hgc : Continuous g) (hge : ∀ u, g (-u) = g u)
  (hgz : ∀ u, a ≤ |u| → g u = 0)
include ha hgc hge hgz
lemma FT_poisson {A : ℝ} (hA : 0 < A) :
    ∫ t : ℝ, FT g t * ((A / (A ^ 2 + t ^ 2) : ℝ) : ℂ)
      = (π : ℂ) * ∫ u : ℝ, (g u : ℂ) * ((Real.exp (-A * |u|) : ℝ) : ℂ) := by
  have h := B4 (fun u => (g u : ℂ)) (integrable_of_supp g hgc hgz).ofReal hA 0
  simp only [sub_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  exact h
lemma FT_poisson_integrable {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) {A : ℝ}
    (hA : 0 < A) : Integrable (fun t => FT g t * ((A / (A ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
  integrable_FT_mul ha hgc hge hgz hdec
    (Complex.continuous_ofReal.comp (Continuous.div continuous_const (by fun_prop)
      (fun t => by positivity))) (B := 1 / A) (fun t => by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀
          (by positivity) hA]
        nlinarith [sq_nonneg t])
lemma FT_const {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) :
    ∫ t : ℝ, FT g t = ((2 * π * g 0 : ℝ) : ℂ) := by
  have h := inversion_even ha hgc hge hgz hdec 0
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  exact h
lemma FT_tau {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) (k : ℕ) :
    ∫ t : ℝ, FT g t * ((tau k t : ℝ) : ℂ)
      = ((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * ((2 * π * g 0 : ℝ) : ℂ)
        - (π : ℂ) * ∫ u : ℝ, (g u : ℂ) *
          ((Real.exp (-(2 * (k : ℝ) + 4) * |u|) : ℝ) : ℂ) := by
  have hA : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
  have e : (fun t => FT g t * ((tau k t : ℝ) : ℂ)) = fun t =>
      ((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * FT g t -
        FT g t * (((2 * (k : ℝ) + 4) / ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    ext t; unfold tau; push_cast; ring
  rw [e, integral_sub ((integrable_FT ha hgc hge hgz hdec).const_mul _)
    (FT_poisson_integrable ha hgc hge hgz hdec hA), integral_const_mul,
    FT_const ha hgc hge hgz hdec, FT_poisson ha hgc hge hgz hA]
theorem FT_tau_sum {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) :
    Integrable (fun t => FT g t * ((∑' k : ℕ, tau k t : ℝ) : ℂ)) ∧
    ∫ t : ℝ, FT g t * ((∑' k : ℕ, tau k t : ℝ) : ℂ)
      = ∑' k : ℕ, ∫ t : ℝ, FT g t * ((tau k t : ℝ) : ℂ) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hdec 0); simpa using this
  set F : ℕ → ℝ → ℂ := fun k t => FT g t * ((tau k t : ℝ) : ℂ) with hF
  have hnorm : ∀ k t, ‖F k t‖ = ‖FT g t‖ * tau k t := by
    intro k t
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (tau_nonneg k t)]
  have hc : ∀ k, Continuous (F k) := fun k =>
    (continuous_FT ha hgc hge hgz).mul (Complex.continuous_ofReal.comp (continuous_tau k))
  have hint : ∀ k, Integrable (F k) := by
    intro k
    have hA : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
    have e : F k = fun t => ((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * FT g t -
        FT g t * (((2 * (k : ℝ) + 4) / ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2) : ℝ) : ℂ) := by
      ext t; simp only [hF]; unfold tau; push_cast; ring
    rw [e]
    exact ((integrable_FT ha hgc hge hgz hdec).const_mul _).sub
      (FT_poisson_integrable ha hgc hge hgz hdec hA)
  have hsum : Summable fun k => ∫ t, ‖F k t‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg _))
      (fun k => ?_) (summable_inv_succ_sq.mul_left (C * (3 / 2 * π)))
    have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hA : (0 : ℝ) < 2 * (k : ℝ) + 4 := by positivity
    set c1 : ℝ := 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 4)) with hc1
    set c2 : ℝ := 1 / (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 4)) with hc2
    have hi1 : Integrable (fun t : ℝ => c1 * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul _
    have hi2 : Integrable (fun t : ℝ => c2 * ((2 * (k : ℝ) + 4) /
        ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2))) := (integrable_poisson hA).const_mul _
    calc ∫ t, ‖F k t‖
        ≤ ∫ t, C * (c1 * (1 + t ^ 2)⁻¹ + c2 * ((2 * (k : ℝ) + 4) /
            ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2))) := by
          refine integral_mono (hint k).norm ((hi1.add hi2).const_mul C) (fun t => ?_)
          simp only
          rw [hnorm]
          calc ‖FT g t‖ * tau k t ≤ C * (1 + t ^ 2)⁻¹ * tau k t :=
                mul_le_mul_of_nonneg_right (hdec t) (tau_nonneg k t)
            _ = C * ((1 + t ^ 2)⁻¹ * tau k t) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (tau_bound k t) hC
      _ = C * (c1 * π + c2 * π) := by
          rw [integral_const_mul, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
            integral_univ_inv_one_add_sq, integral_poisson hA]
      _ ≤ C * (3 / 2 * π) * (1 / ((k : ℝ) + 1) ^ 2) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hC
          rw [hc1, hc2]
          have : 1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 4)) * π +
              1 / (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 4)) * π
              = 3 / 2 * π * (1 / (((k : ℝ) + 1) * (2 * (k : ℝ) + 4))) := by
            field_simp; ring
          rw [this]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
  have hpt : ∀ t, Summable fun k => ‖F k t‖ := by
    intro t
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      (summable_inv_succ_sq.mul_left (‖FT g t‖ * (1 + t ^ 2)))
    rw [hnorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (tau_le k t) (norm_nonneg _)
  have e : ∀ t : ℝ, FT g t * ((∑' k : ℕ, tau k t : ℝ) : ℂ) = ∑' k, F k t := by
    intro t; rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine ⟨?_, ?_⟩
  · simp_rw [e]
    exact integrable_tsum_fun hint hc hsum hpt
  · rw [integral_congr_ae (ae_of_all _ e)]
    exact (integral_tsum_of_summable_integral_norm hint hsum).symm
lemma FT_prime_integrable {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) :
    Integrable (fun t => FT g t * ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) /
        (n : ℝ) ^ 2 * Real.cos (t * Real.log n) : ℝ) : ℂ)) := by
  have hc0 : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 := fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hb : ∀ (n : ℕ) (t : ℝ), ‖(ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
      Real.cos (t * Real.log n)‖ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 := by
    intro n t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 n)]
    exact mul_le_of_le_one_right (hc0 n) (Real.abs_cos_le_one _)
  refine integrable_FT_mul ha hgc hge hgz hdec
    (Complex.continuous_ofReal.comp (continuous_tsum (fun n => by fun_prop)
      summable_vonMangoldt_div_sq hb))
    (B := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2) (fun t => ?_)
  rw [Complex.norm_real]
  exact tsum_of_norm_bounded summable_vonMangoldt_div_sq.hasSum (fun n => hb n t)
end Even3
noncomputable def Ival (a β : ℝ) : ℝ := ∫ u : ℝ, tri a u * Real.exp (-β * |u|)
lemma Ival_eq (a A : ℝ) :
    ∫ u : ℝ, ((tri a u * Real.exp (3 / 2 * |u|) : ℝ) : ℂ) * ((Real.exp (-A * |u|) : ℝ) : ℂ)
      = ((Ival a (A - 3 / 2) : ℝ) : ℂ) := by
  unfold Ival
  rw [← integral_complex_ofReal]
  congr 1; ext u
  rw [← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
  congr 3; ring
section Even4
variable {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hgc : Continuous g) (hge : ∀ u, g (-u) = g u)
  (hgz : ∀ u, a ≤ |u| → g u = 0)
include ha hgc hge hgz
lemma prime_term {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) (L : ℝ) :
    ∫ t : ℝ, FT g t * ((Real.cos (t * L) : ℝ) : ℂ) = ((2 * π * g L : ℝ) : ℂ) := by
  have e : ∀ t : ℝ, FT g t * ((Real.cos (t * L) : ℝ) : ℂ)
      = (FT g t * cexp (↑L * ↑t * I) + FT g t * cexp (↑(-L) * ↑t * I)) / 2 := by
    intro t
    rw [Complex.ofReal_cos, Complex.cos]
    have e1 : (↑(t * L) : ℂ) * I = ↑L * ↑t * I := by push_cast; ring
    have e2 : -(↑(t * L) : ℂ) * I = ↑(-L) * ↑t * I := by push_cast; ring
    rw [e1, e2]; ring
  have i1 := integrable_FT_mul ha hgc hge hgz hdec (φ := fun t : ℝ => cexp (↑L * ↑t * I))
    (by fun_prop) (B := 1) (fun t => by
      rw [show (↑L * ↑t * I : ℂ) = ↑(L * t) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  have i2 := integrable_FT_mul ha hgc hge hgz hdec (φ := fun t : ℝ => cexp (↑(-L) * ↑t * I))
    (by fun_prop) (B := 1) (fun t => by
      rw [show (↑(-L) * ↑t * I : ℂ) = ↑(-L * t) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  simp_rw [e]
  rw [integral_div, integral_add i1 i2, inversion_even ha hgc hge hgz hdec,
    inversion_even ha hgc hge hgz hdec, hge L]
  push_cast
  ring
theorem prime_sum {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹) :
    ∫ t : ℝ, FT g t * ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n) : ℝ) : ℂ)
      = ((2 * π * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
          g (Real.log n) : ℝ) : ℂ) := by
  set c : ℕ → ℝ := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    simp only [hc]; exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hcs : Summable c := summable_vonMangoldt_div_sq
  set F : ℕ → ℝ → ℂ := fun n t => FT g t * ((c n * Real.cos (t * Real.log n) : ℝ) : ℂ) with hF
  have hFn : ∀ n t, ‖F n t‖ ≤ ‖FT g t‖ * c n := by
    intro n t
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 n)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (hc0 n) (Real.abs_cos_le_one _)) (norm_nonneg _)
  have hint : ∀ n, Integrable (F n) := fun n =>
    integrable_FT_mul ha hgc hge hgz hdec (by fun_prop) (B := c n) (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 n)]
      exact mul_le_of_le_one_right (hc0 n) (Real.abs_cos_le_one _))
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
      (fun n => ?_) (hcs.mul_left (∫ t, ‖FT g t‖))
    calc ∫ t, ‖F n t‖ ≤ ∫ t, ‖FT g t‖ * c n :=
          integral_mono (hint n).norm ((integrable_FT ha hgc hge hgz hdec).norm.mul_const _) (hFn n)
      _ = (∫ t, ‖FT g t‖) * c n := integral_mul_const _ _
  have e : ∀ t : ℝ, FT g t * ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n) : ℝ) : ℂ) = ∑' n, F n t := by
    intro t; rw [Complex.ofReal_tsum, ← tsum_mul_left]
  rw [integral_congr_ae (ae_of_all _ e), ← integral_tsum_of_summable_integral_norm hint hsum,
    ← tsum_mul_left, Complex.ofReal_tsum]
  congr 1; ext n
  simp only [hF]
  simp_rw [Complex.ofReal_mul, ← mul_assoc, mul_comm (FT g _) (c n : ℂ), mul_assoc]
  rw [integral_const_mul, prime_term ha hgc hge hgz hdec]
  simp only [hc]
  push_cast
  ring
theorem D1 {ι : Type*} [Countable ι] (γ : ι → ℝ) (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹)
    {C : ℝ} (hdec : ∀ t : ℝ, ‖FT g t‖ ≤ C * (1 + t ^ 2)⁻¹)
    (hC6 : ∀ t : ℝ, ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n)
      = 1 / (1 + t ^ 2) - ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2)
        + ∑' k : ℕ, tau k t - (Real.eulerMascheroniConstant + Real.log π) / 2) :
    (π : ℂ) * ∑' i, ∫ u : ℝ, (g u : ℂ) * ((Real.exp (-(3 / 2) * |u|) : ℝ) : ℂ) *
        cexp (↑(γ i) * ↑u * I)
      = (π : ℂ) * (∫ u : ℝ, (g u : ℂ) * ((Real.exp (-1 * |u|) : ℝ) : ℂ))
        + ∑' k : ℕ, (((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * ((2 * π * g 0 : ℝ) : ℂ)
            - (π : ℂ) * ∫ u : ℝ, (g u : ℂ) * ((Real.exp (-(2 * (k : ℝ) + 4) * |u|) : ℝ) : ℂ))
        - ((Real.eulerMascheroniConstant + Real.log π) / 2 : ℝ) * ((2 * π * g 0 : ℝ) : ℂ)
        - ((2 * π * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
            g (Real.log n) : ℝ) : ℂ) := by
  set c : ℝ := (Real.eulerMascheroniConstant + Real.log π) / 2 with hc
  have hpt : ∀ t, FT g t * ((∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ)
      = (FT g t * ((1 / (1 ^ 2 + t ^ 2) : ℝ) : ℂ) + FT g t * ((∑' k : ℕ, tau k t : ℝ) : ℂ))
        - (c : ℂ) * FT g t
        - FT g t * ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
            Real.cos (t * Real.log n) : ℝ) : ℂ) := by
    intro t
    rw [hC6 t, show (1 : ℝ) ^ 2 = 1 by norm_num]
    simp only [Complex.ofReal_sub, Complex.ofReal_add]
    ring
  have iP1 := FT_poisson_integrable ha hgc hge hgz hdec (A := 1) one_pos
  obtain ⟨iT, vT⟩ := FT_tau_sum ha hgc hge hgz hdec
  have iC := (integrable_FT ha hgc hge hgz hdec).const_mul (c : ℂ)
  have iP := FT_prime_integrable ha hgc hge hgz hdec
  have iA : Integrable (fun t => FT g t * ((1 / (1 ^ 2 + t ^ 2) : ℝ) : ℂ) +
      FT g t * ((∑' k : ℕ, tau k t : ℝ) : ℂ)) := iP1.add iT
  have iB : Integrable (fun t => (FT g t * ((1 / (1 ^ 2 + t ^ 2) : ℝ) : ℂ) +
      FT g t * ((∑' k : ℕ, tau k t : ℝ) : ℂ)) - (c : ℂ) * FT g t) := iA.sub iC
  have key := integral_congr_ae (μ := volume) (ae_of_all _ hpt)
  rw [integral_sub iB iP, integral_sub iA iC,
    integral_add iP1 iT, prime_sum ha hgc hge hgz hdec, integral_const_mul,
    FT_const ha hgc hge hgz hdec, FT_poisson ha hgc hge hgz one_pos, vT] at key
  simp_rw [FT_tau ha hgc hge hgz hdec] at key
  have ez : ∀ t, FT g t * ((∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ)
      = ∑' i, FT g t * (((3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2) : ℝ) : ℂ) := by
    intro t; rw [Complex.ofReal_tsum, ← tsum_mul_left]
  rw [integral_congr_ae (ae_of_all _ ez)] at key
  rw [zero_sum_interchange γ hγ (FT g) (continuous_FT ha hgc hge hgz).aestronglyMeasurable C hdec
    (by norm_num : (0 : ℝ) < 3 / 2)] at key
  unfold FT at key
  simp_rw [B4 (fun u => (g u : ℂ)) (integrable_of_supp g hgc hgz).ofReal
    (by norm_num : (0 : ℝ) < 3 / 2)] at key
  rw [tsum_mul_left] at key
  rw [key]
end Even4
theorem E1 {ι : Type*} [Countable ι] (γ : ι → ℝ) (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹)
    {a : ℝ} (ha : 0 < a) (hlog : a ≤ Real.log 2)
    (hC6 : ∀ t : ℝ, ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n)
      = 1 / (1 + t ^ 2) - ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2)
        + ∑' k : ℕ, tau k t - (Real.eulerMascheroniConstant + Real.log π) / 2) :
    ∑' i, fejer a (γ i) = Ival a (-1 / 2)
      + ∑' k : ℕ, (1 / ((k : ℝ) + 1) - Ival a (2 * ((k : ℝ) + 1) + 1 / 2))
      - Real.eulerMascheroniConstant - Real.log π := by
  set g : ℝ → ℝ := fun u => tri a u * Real.exp (3 / 2 * |u|) with hg
  have hgc : Continuous g := by rw [hg]; have := continuous_tri a; fun_prop
  have hge : ∀ u, g (-u) = g u := fun u => by simp only [hg, tri_neg, abs_neg]
  have hgz : ∀ u, a ≤ |u| → g u = 0 := fun u hu => by simp only [hg, tri_eq_zero ha hu, zero_mul]
  obtain ⟨C, hC⟩ := decay_tri_exp ha (3 / 2)
  have key := D1 ha hgc hge hgz γ hγ hC hC6
  have hP : ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 * g (Real.log n)
      = 0 := by
    refine (tsum_congr (fun n => ?_)).trans tsum_zero
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hv : ArithmeticFunction.vonMangoldt n = 0 := by interval_cases n <;> simp
      simp [hv]
    · have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      rw [hgz _ (by rw [abs_of_nonneg ((Real.log_nonneg (by norm_num)).trans h2)]; linarith),
        mul_zero]
  have hZ : ∀ i, ∫ u : ℝ, (g u : ℂ) * ((Real.exp (-(3 / 2) * |u|) : ℝ) : ℂ) *
      cexp (↑(γ i) * ↑u * I) = (fejer a (γ i) : ℂ) := by
    intro i
    rw [← fourier_tri ha]
    congr 1; ext u
    simp only [hg]
    have : Real.exp (3 / 2 * |u|) * Real.exp (-(3 / 2) * |u|) = 1 := by
      rw [← Real.exp_add]; simp
    rw [show (↑u * ↑(γ i) * I : ℂ) = ↑(γ i) * ↑u * I by ring]
    congr 1
    rw [Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_mul, this, Complex.ofReal_one, mul_one]
  simp_rw [hZ] at key
  simp only [hg] at key
  rw [hP, Ival_eq] at key
  simp_rw [Ival_eq] at key
  have h0 : tri a 0 * Real.exp (3 / 2 * |(0 : ℝ)|) = 1 := by simp [tri]
  rw [h0] at key
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_pos.ne'
  have hsum : ∑' k : ℕ, (((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * ((2 * π * 1 : ℝ) : ℂ) -
        (π : ℂ) * ((Ival a (2 * (k : ℝ) + 4 - 3 / 2) : ℝ) : ℂ))
      = (π : ℂ) * ((∑' k : ℕ, (1 / ((k : ℝ) + 1) - Ival a (2 * ((k : ℝ) + 1) + 1 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    congr 1; ext k
    have hK : ((k : ℂ) + 1) ≠ 0 := by
      have : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_ne_zero]; positivity
    rw [show 2 * (k : ℝ) + 4 - 3 / 2 = 2 * ((k : ℝ) + 1) + 1 / 2 by ring]
    push_cast
    field_simp
  rw [hsum, show (1 : ℝ) - 3 / 2 = -1 / 2 by norm_num] at key
  have key2 : (π : ℂ) * ((∑' i, fejer a (γ i) : ℝ) : ℂ) = (π : ℂ) * ((Ival a (-1 / 2) +
      ∑' k : ℕ, (1 / ((k : ℝ) + 1) - Ival a (2 * ((k : ℝ) + 1) + 1 / 2)) -
      Real.eulerMascheroniConstant - Real.log π : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, key]
    push_cast
    ring
  have := mul_left_cancel₀ hpi key2
  exact_mod_cast this
lemma ibp_cos_gen (h h1 h2 : ℝ → ℝ) (hd : ∀ x, HasDerivAt h (h1 x) x)
    (hd1 : ∀ x, HasDerivAt h1 (h2 x) x) (hc2 : Continuous h2) (p q : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∫ x in p..q, h x * Real.cos (x * t)
      = (h q * Real.sin (q * t) / t + h1 q * Real.cos (q * t) / t ^ 2
          - (h p * Real.sin (p * t) / t + h1 p * Real.cos (p * t) / t ^ 2))
        - (∫ x in p..q, h2 x * Real.cos (x * t)) / t ^ 2 := by
  have hc : Continuous h := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  have hF : ∀ x ∈ uIcc p q, HasDerivAt
      (fun x => h x * Real.sin (x * t) / t + h1 x * Real.cos (x * t) / t ^ 2)
      (h x * Real.cos (x * t) + h2 x * Real.cos (x * t) / t ^ 2) x := by
    intro x _
    have hs : HasDerivAt (fun u : ℝ => Real.sin (u * t)) (Real.cos (x * t) * t) x := by
      simpa using ((hasDerivAt_id x).mul_const t).sin
    have hco : HasDerivAt (fun u : ℝ => Real.cos (u * t)) (-Real.sin (x * t) * t) x := by
      simpa using ((hasDerivAt_id x).mul_const t).cos
    refine ((((hd x).mul hs).div_const t).add (((hd1 x).mul hco).div_const (t ^ 2))).congr_deriv ?_
    field_simp
    ring
  have hi1 : IntervalIntegrable (fun x => h x * Real.cos (x * t)) volume p q := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun x => h2 x * Real.cos (x * t) / t ^ 2) volume p q := by
    apply Continuous.intervalIntegrable; fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at this
  linear_combination this
lemma abs_intervalIntegral_cos_le {f : ℝ → ℝ} {p q M : ℝ} (hpq : p ≤ q)
    (hM : ∀ x ∈ Icc p q, ‖f x‖ ≤ M) (t : ℝ) :
    |∫ x in p..q, f x * Real.cos (x * t)| ≤ M * (q - p) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := M)
    (f := fun x => f x * Real.cos (x * t)) (fun x hx => by
      rw [uIoc_of_le hpq] at hx
      have h1 := hM x (Ioc_subset_Icc_self hx)
      rw [Real.norm_eq_abs] at h1 ⊢
      rw [abs_mul]
      have := Real.abs_cos_le_one (x * t)
      nlinarith [abs_nonneg (f x)])
  rwa [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ q - p)] at this
theorem decay_even2 {a p m : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hpm : p ≤ m) (hma : m ≤ a)
    (g hA hA1 hA2 hB hB1 hB2 : ℝ → ℝ) (hgc : Continuous g)
    (hge : ∀ u, g (-u) = g u) (hgz : ∀ u, a ≤ |u| → g u = 0)
    (hg0 : ∀ u ∈ Icc 0 p, g u = 0) (hgA : ∀ u ∈ Icc p m, g u = hA u)
    (hgB : ∀ u ∈ Icc m a, g u = hB u)
    (hdA : ∀ x, HasDerivAt hA (hA1 x) x) (hdA1 : ∀ x, HasDerivAt hA1 (hA2 x) x)
    (hdB : ∀ x, HasDerivAt hB (hB1 x) x) (hdB1 : ∀ x, HasDerivAt hB1 (hB2 x) x)
    (hcA : Continuous hA2) (hcB : Continuous hB2)
    (hAp : hA p = 0) (hAB : hA m = hB m) (hBa : hB a = 0) :
    ∃ C, ∀ t : ℝ, ‖∫ u : ℝ, (g u : ℂ) * cexp (↑u * ↑t * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn (hgc.continuousOn (s := Icc 0 a))
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcA.continuousOn (s := Icc p m))
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcB.continuousOn (s := Icc m a))
  have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA p ⟨le_refl _, hpm⟩)
  have hMB0 : 0 ≤ MB := (norm_nonneg _).trans (hMB m ⟨le_refl _, hma⟩)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 ⟨le_refl _, ha.le⟩)
  refine ⟨2 * S * a + 2 * (|hA1 m| + |hA1 p| + |hB1 a| + |hB1 m| + MA * (m - p) + MB * (a - m)),
    fun t => ?_⟩
  rw [fourier_even ha g hgc hge hgz, Complex.norm_real, Real.norm_eq_abs]
  set J := ∫ u in (0 : ℝ)..a, 2 * g u * Real.cos (u * t) with hJ
  have c1 : |J| ≤ 2 * S * a := by
    have h := abs_intervalIntegral_cos_le (f := fun u => 2 * g u) ha.le (M := 2 * S)
      (fun x hx => by
        have := hS x hx
        rw [Real.norm_eq_abs] at this ⊢
        rw [abs_mul, abs_two]; linarith) t
    rw [sub_zero] at h
    rw [hJ]; simpa only [mul_assoc] using h
  have c2 : |J| * t ^ 2 ≤
      2 * (|hA1 m| + |hA1 p| + |hB1 a| + |hB1 m| + MA * (m - p) + MB * (a - m)) := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      have : 0 ≤ MA * (m - p) := mul_nonneg hMA0 (by linarith)
      have : 0 ≤ MB * (a - m) := mul_nonneg hMB0 (by linarith)
      positivity
    have hint : ∀ r s : ℝ, IntervalIntegrable (fun u => 2 * g u * Real.cos (u * t)) volume r s :=
      fun r s => by apply Continuous.intervalIntegrable; fun_prop
    have hsplit : J = 2 * (∫ x in p..m, hA x * Real.cos (x * t)) +
        2 * ∫ x in m..a, hB x * Real.cos (x * t) := by
      rw [hJ, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 p) (hint p a),
        ← intervalIntegral.integral_add_adjacent_intervals (hint p m) (hint m a),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have z : ∫ u in (0 : ℝ)..p, 2 * g u * Real.cos (u * t) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
          rw [uIcc_of_le hp] at hx; simp only [hg0 x hx]; ring)]
        simp
      rw [z, zero_add]
      congr 1
      · refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [uIcc_of_le hpm] at hx; simp only [hgA x hx]; ring
      · refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [uIcc_of_le hma] at hx; simp only [hgB x hx]; ring
    have hJt : J * t ^ 2 = 2 * (hA1 m * Real.cos (m * t) - hA1 p * Real.cos (p * t)
        + hB1 a * Real.cos (a * t) - hB1 m * Real.cos (m * t)
        - (∫ x in p..m, hA2 x * Real.cos (x * t)) - ∫ x in m..a, hB2 x * Real.cos (x * t)) := by
      rw [hsplit, ibp_cos_gen hA hA1 hA2 hdA hdA1 hcA p m ht,
        ibp_cos_gen hB hB1 hB2 hdB hdB1 hcB m a ht, hAp, hBa, ← hAB]
      field_simp
      ring
    have bA := abs_intervalIntegral_cos_le hpm hMA t
    have bB := abs_intervalIntegral_cos_le hma hMB t
    have q1 := abs_le.mp (show |hA1 m * Real.cos (m * t)| ≤ |hA1 m| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have q2 := abs_le.mp (show |hA1 p * Real.cos (p * t)| ≤ |hA1 p| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have q3 := abs_le.mp (show |hB1 a * Real.cos (a * t)| ≤ |hB1 a| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have q4 := abs_le.mp (show |hB1 m * Real.cos (m * t)| ≤ |hB1 m| by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have q5 := abs_le.mp bA
    have q6 := abs_le.mp bB
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    rw [show |J| * t ^ 2 = |J * t ^ 2| by rw [abs_mul, abs_of_nonneg ht2], hJt, abs_le]
    constructor <;> linarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg J]
noncomputable def wE (a c u : ℝ) : ℝ := (tri a (u - c) + tri a (-u - c)) / 2
lemma tri_shift_zero {a c u : ℝ} (ha : 0 < a) (hu : |c| + a ≤ |u|) : tri a (u - c) = 0 := by
  apply tri_eq_zero ha
  have := abs_sub_abs_le_abs_sub u c
  linarith
lemma continuous_wE (a c : ℝ) : Continuous (wE a c) := by
  unfold wE; have := continuous_tri a; fun_prop
lemma fourier_wE {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    ∫ u : ℝ, (wE a c u : ℂ) * cexp (↑u * ↑t * I) = ((Real.cos (c * t) * fejer a t : ℝ) : ℂ) := by
  have i1 : Integrable (fun u : ℝ => (tri a (u - c) : ℂ) * cexp (↑u * ↑t * I)) := by
    refine ((integrable_of_supp (a := |c| + a) (fun u => tri a (u - c))
      (by have := continuous_tri a; fun_prop) (fun u hu => tri_shift_zero ha hu)).ofReal
      (𝕜 := ℂ)).mul_bdd (c := 1) ?_ ?_
    · exact (by fun_prop : Continuous fun u : ℝ => cexp (↑u * ↑t * I)).aestronglyMeasurable
    · exact ae_of_all _ (fun u => (by
        rw [show (↑u * ↑t * I : ℂ) = ↑(u * t) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I] : ‖cexp (↑u * ↑t * I)‖ ≤ 1))
  have i2 : Integrable (fun u : ℝ => (tri a (-u - c) : ℂ) * cexp (↑u * ↑t * I)) := by
    refine ((integrable_of_supp (a := |c| + a) (fun u => tri a (-u - c))
      (by have := continuous_tri a; fun_prop) (fun u hu => tri_shift_zero ha
        (by rwa [abs_neg]))).ofReal (𝕜 := ℂ)).mul_bdd (c := 1) ?_ ?_
    · exact (by fun_prop : Continuous fun u : ℝ => cexp (↑u * ↑t * I)).aestronglyMeasurable
    · exact ae_of_all _ (fun u => (by
        rw [show (↑u * ↑t * I : ℂ) = ↑(u * t) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I] : ‖cexp (↑u * ↑t * I)‖ ≤ 1))
  have e : (fun u : ℝ => (wE a c u : ℂ) * cexp (↑u * ↑t * I)) = fun u =>
      ((tri a (u - c) : ℂ) * cexp (↑u * ↑t * I) + (tri a (-u - c) : ℂ) * cexp (↑u * ↑t * I)) / 2 := by
    ext u; unfold wE; push_cast; ring
  have h2 : ∫ u : ℝ, (tri a (-u - c) : ℂ) * cexp (↑u * ↑t * I)
      = cexp (↑c * ↑(-t) * I) * (fejer a (-t) : ℂ) := by
    rw [← fourier_tri_shift ha c (-t), ← integral_neg_eq_self]
    congr 1; ext u
    rw [neg_neg]
    congr 2; push_cast; ring
  rw [e, integral_div, integral_add i1 i2, fourier_tri_shift ha c t, h2, fejer_neg]
  have : cexp (↑c * ↑t * I) + cexp (↑c * -↑t * I) = 2 * Complex.cos (↑c * ↑t) := by
    rw [Complex.cos]; push_cast; ring_nf
  push_cast
  rw [← add_mul, this]
  ring
theorem decay_wE {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ∃ C, ∀ t : ℝ, ‖∫ u : ℝ, ((wE a c u * Real.exp (3 / 2 * |u|) : ℝ) : ℂ) * cexp (↑u * ↑t * I)‖
      ≤ C * (1 + t ^ 2)⁻¹ := by
  have he : ∀ x : ℝ, HasDerivAt (fun u : ℝ => Real.exp (3 / 2 * u)) (Real.exp (3 / 2 * x) * (3 / 2)) x := by
    intro x; simpa using ((hasDerivAt_id x).const_mul (3 / 2 : ℝ)).exp
  have hlA : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 1 - (c - u) / a) (1 / a) x := by
    intro x
    exact (((hasDerivAt_id' x).const_sub c).div_const a |>.const_sub 1).congr_deriv (by ring)
  have hlB : ∀ x : ℝ, HasDerivAt (fun u : ℝ => 1 - (u - c) / a) (-(1 / a)) x := by
    intro x
    exact (((hasDerivAt_id' x).sub_const c).div_const a |>.const_sub 1).congr_deriv (by ring)
  have hwpos : ∀ u, 0 ≤ u → tri a (-u - c) = 0 := fun u hu =>
    tri_eq_zero ha (by rw [abs_of_nonpos (by linarith)]; linarith)
  refine decay_even2 (a := c + a) (p := c - a) (m := c) (by linarith) (by linarith)
    (by linarith) (by linarith) (fun u => wE a c u * Real.exp (3 / 2 * |u|))
    (fun u => 1 / 2 * ((1 - (c - u) / a) * Real.exp (3 / 2 * u)))
    (fun u => 1 / 2 * (1 / a * Real.exp (3 / 2 * u) + (1 - (c - u) / a) * (Real.exp (3 / 2 * u) * (3 / 2))))
    (fun u => 1 / 2 * (1 / a * (Real.exp (3 / 2 * u) * (3 / 2)) +
      (1 / a * (Real.exp (3 / 2 * u) * (3 / 2)) +
        (1 - (c - u) / a) * (Real.exp (3 / 2 * u) * (3 / 2) * (3 / 2)))))
    (fun u => 1 / 2 * ((1 - (u - c) / a) * Real.exp (3 / 2 * u)))
    (fun u => 1 / 2 * (-(1 / a) * Real.exp (3 / 2 * u) + (1 - (u - c) / a) * (Real.exp (3 / 2 * u) * (3 / 2))))
    (fun u => 1 / 2 * (-(1 / a) * (Real.exp (3 / 2 * u) * (3 / 2)) +
      (-(1 / a) * (Real.exp (3 / 2 * u) * (3 / 2)) +
        (1 - (u - c) / a) * (Real.exp (3 / 2 * u) * (3 / 2) * (3 / 2)))))
    (by have := continuous_wE a c; fun_prop)
    (fun u => by simp only [wE, abs_neg, neg_neg]; ring)
    (fun u hu => by
      simp only [wE]
      rw [tri_shift_zero ha (by rwa [abs_of_nonneg (by linarith : 0 ≤ c)]),
        tri_shift_zero ha (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ c)]; exact hu)]
      ring)
    (fun u hu => by
      simp only [wE, hwpos u hu.1]
      rw [tri_eq_zero ha (by rw [abs_of_nonpos (by linarith [hu.2])]; linarith [hu.2])]
      ring)
    (fun u hu => by
      have h0 : 0 ≤ u := by linarith [hu.1]
      simp only [wE, hwpos u h0, abs_of_nonneg h0]
      unfold tri
      rw [abs_of_nonpos (by linarith [hu.2]), max_eq_right (by
        have : -(u - c) / a ≤ 1 := by rw [div_le_one ha]; linarith [hu.1]
        linarith)]
      ring)
    (fun u hu => by
      have h0 : 0 ≤ u := by linarith [hu.1]
      simp only [wE, hwpos u h0, abs_of_nonneg h0]
      unfold tri
      rw [abs_of_nonneg (by linarith [hu.1]), max_eq_right (by
        have : (u - c) / a ≤ 1 := by rw [div_le_one ha]; linarith [hu.2]
        linarith)]
      ring)
    (fun x => ((hlA x).mul (he x)).const_mul (1 / 2))
    (fun x => (((he x).const_mul (1 / a)).add ((hlA x).mul ((he x).mul_const (3 / 2)))).const_mul (1 / 2))
    (fun x => ((hlB x).mul (he x)).const_mul (1 / 2))
    (fun x => (((he x).const_mul (-(1 / a))).add ((hlB x).mul ((he x).mul_const (3 / 2)))).const_mul (1 / 2))
    (by fun_prop) (by fun_prop)
    (by field_simp; ring) (by ring) (by field_simp; ring)
lemma wE_neg (a c u : ℝ) : wE a c (-u) = wE a c u := by
  unfold wE; rw [neg_neg]; ring
lemma wE_zero {a c u : ℝ} (ha : 0 < a) (hac : a ≤ c) (hu : c + a ≤ |u|) : wE a c u = 0 := by
  unfold wE
  rw [tri_shift_zero ha (by rwa [abs_of_nonneg (by linarith : 0 ≤ c)]),
    tri_shift_zero ha (by rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ c)]; exact hu)]
  ring
lemma integral_wE {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (β : ℝ) :
    ∫ u : ℝ, wE a c u * Real.exp (β * |u|) = ∫ u : ℝ, tri a (u - c) * Real.exp (β * u) := by
  have hz : ∀ u, |c| + a ≤ |u| → tri a (u - c) * Real.exp (β * |u|) = 0 := fun u hu => by
    rw [tri_shift_zero ha hu, zero_mul]
  have i1 : Integrable (fun u : ℝ => tri a (u - c) * Real.exp (β * |u|)) :=
    integrable_of_supp _ (by have := continuous_tri a; fun_prop) hz
  have i2 : Integrable (fun u : ℝ => tri a (-u - c) * Real.exp (β * |u|)) :=
    integrable_of_supp (a := |c| + a) _ (by have := continuous_tri a; fun_prop) (fun u hu => by
      rw [tri_shift_zero ha (by rwa [abs_neg] : |c| + a ≤ |-u|), zero_mul])
  have e : (fun u : ℝ => wE a c u * Real.exp (β * |u|)) = fun u =>
      (tri a (u - c) * Real.exp (β * |u|) + tri a (-u - c) * Real.exp (β * |u|)) / 2 := by
    ext u; unfold wE; ring
  have h2 : ∫ u : ℝ, tri a (-u - c) * Real.exp (β * |u|)
      = ∫ u : ℝ, tri a (u - c) * Real.exp (β * |u|) := by
    rw [← integral_neg_eq_self]; simp only [neg_neg, abs_neg]
  rw [e, integral_div, integral_add i1 i2, h2, add_self_div_two]
  congr 1; ext u
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [tri_eq_zero ha (by rw [abs_of_neg (by linarith)]; linarith), zero_mul, zero_mul]
theorem E3 {ι : Type*} [Countable ι] (γ : ι → ℝ) (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹)
    {a c : ℝ} (ha : 0 < a) (hac : a < c)
    (hC6 : ∀ t : ℝ, ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n)
      = 1 / (1 + t ^ 2) - ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2)
        + ∑' k : ℕ, tau k t - (Real.eulerMascheroniConstant + Real.log π) / 2) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        tri a (Real.log n - c)
      = (∫ u : ℝ, tri a (u - c) * Real.exp (1 / 2 * u))
        - ∑' i, Real.cos (c * γ i) * fejer a (γ i)
        - ∑' k : ℕ, ∫ u : ℝ, tri a (u - c) * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * u) := by
  set g : ℝ → ℝ := fun u => wE a c u * Real.exp (3 / 2 * |u|) with hg
  have hgc : Continuous g := by rw [hg]; have := continuous_wE a c; fun_prop
  have hge : ∀ u, g (-u) = g u := fun u => by simp only [hg, wE_neg, abs_neg]
  have hgz : ∀ u, c + a ≤ |u| → g u = 0 := fun u hu => by
    simp only [hg, wE_zero ha hac.le hu, zero_mul]
  obtain ⟨C, hC⟩ := decay_wE ha hac.le
  have key := D1 (a := c + a) (by linarith) hgc hge hgz γ hγ hC hC6
  have hg0 : g 0 = 0 := by
    simp only [hg, wE, zero_sub, neg_zero]
    rw [tri_eq_zero ha (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)]
    ring
  have hI : ∀ A : ℝ, ∫ u : ℝ, (g u : ℂ) * ((Real.exp (-A * |u|) : ℝ) : ℂ)
      = ((∫ u : ℝ, tri a (u - c) * Real.exp ((3 / 2 - A) * u) : ℝ) : ℂ) := by
    intro A
    rw [← integral_wE ha hac.le, ← integral_complex_ofReal]
    congr 1; ext u
    simp only [hg]
    rw [← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
    congr 3; ring
  have hZ : ∀ i, ∫ u : ℝ, (g u : ℂ) * ((Real.exp (-(3 / 2) * |u|) : ℝ) : ℂ) *
      cexp (↑(γ i) * ↑u * I) = ((Real.cos (c * γ i) * fejer a (γ i) : ℝ) : ℂ) := by
    intro i
    rw [← fourier_wE ha]
    congr 1; ext u
    simp only [hg]
    have : Real.exp (3 / 2 * |u|) * Real.exp (-(3 / 2) * |u|) = 1 := by
      rw [← Real.exp_add]; simp
    rw [show (↑u * ↑(γ i) * I : ℂ) = ↑(γ i) * ↑u * I by ring]
    congr 1
    rw [Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_mul, this, Complex.ofReal_one, mul_one]
  have hP : ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 * g (Real.log n)
      = 1 / 2 * ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        tri a (Real.log n - c) := by
    rw [← tsum_mul_left]
    congr 1; ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hn : (0 : ℝ) < n := by exact_mod_cast hn0
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn0)
    simp only [hg, wE, abs_of_nonneg hl]
    rw [tri_eq_zero (u := -Real.log n - c) ha (by rw [abs_of_nonpos (by linarith)]; linarith)]
    have e1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) = Real.exp (Real.log n * (-(1 / 2))) :=
      Real.rpow_def_of_pos hn _
    have e2 : (n : ℝ) ^ 2 = Real.exp (Real.log n * 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn]; norm_num
    have e3 : Real.exp (3 / 2 * Real.log n)
        = Real.exp (Real.log n * 2) * Real.exp (Real.log n * (-(1 / 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, e3]
    have : Real.exp (Real.log n * 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
    ring
  simp_rw [hZ, hI] at key
  rw [hg0, hP] at key
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_pos.ne'
  have hT : ∑' k : ℕ, (((1 / (2 * ((k : ℝ) + 1)) : ℝ) : ℂ) * ((2 * π * 0 : ℝ) : ℂ) -
        (π : ℂ) * ((∫ u : ℝ, tri a (u - c) * Real.exp ((3 / 2 - (2 * (k : ℝ) + 4)) * u) : ℝ) : ℂ))
      = -((π : ℂ) * ((∑' k : ℕ, ∫ u : ℝ, tri a (u - c) *
          Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * u) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left, ← tsum_neg]
    congr 1; ext k
    rw [show 3 / 2 - (2 * (k : ℝ) + 4) = -(2 * ((k : ℝ) + 1) + 1 / 2) by ring]
    push_cast
    ring
  rw [hT, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at key
  have key2 : (π : ℂ) * ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * tri a (Real.log n - c) : ℝ) : ℂ)
      = (π : ℂ) * (((∫ u : ℝ, tri a (u - c) * Real.exp (1 / 2 * u))
        - ∑' i, Real.cos (c * γ i) * fejer a (γ i)
        - ∑' k : ℕ, ∫ u : ℝ, tri a (u - c) * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * u) : ℝ) : ℂ) := by
    have k' := key
    rw [← Complex.ofReal_tsum] at k'
    push_cast at k' ⊢
    linear_combination k'
  have := mul_left_cancel₀ hpi key2
  exact_mod_cast this
lemma Ival_formula {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : b ≠ 0) :
    Ival a b = 2 * (1 / b - (1 - Real.exp (-(a * b))) / (a * b ^ 2)) := by
  set g : ℝ → ℝ := fun u => tri a u * Real.exp (-b * |u|) with hg
  have hgc : Continuous g := by rw [hg]; have := continuous_tri a; fun_prop
  have hge : ∀ u, g (-u) = g u := fun u => by simp only [hg, tri_neg, abs_neg]
  have hgz : ∀ u, a ≤ |u| → g u = 0 := fun u hu => by simp only [hg, tri_eq_zero ha hu, zero_mul]
  have h := fourier_even ha g hgc hge hgz 0
  simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Real.cos_zero] at h
  rw [integral_complex_ofReal] at h
  have h' : Ival a b = ∫ u in (0 : ℝ)..a, 2 * g u := by unfold Ival; exact_mod_cast h
  rw [h', intervalIntegral.integral_congr (g := fun u => 2 * ((1 - u / a) * Real.exp (-b * u)))
    (fun u hu => by
      rw [uIcc_of_le ha.le] at hu
      simp only [hg, tri_of_nonneg ha hu.1 hu.2, abs_of_nonneg hu.1])]
  have hd : ∀ x ∈ uIcc (0 : ℝ) a, HasDerivAt
      (fun u : ℝ => 2 * (-(1 - u / a) * Real.exp (-b * u) / b + Real.exp (-b * u) / (a * b ^ 2)))
      (2 * ((1 - x / a) * Real.exp (-b * x))) x := by
    intro x _
    have he : HasDerivAt (fun u : ℝ => Real.exp (-b * u)) (Real.exp (-b * x) * (-b)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-b)).exp
    have hl : HasDerivAt (fun u : ℝ => -(1 - u / a)) (1 / a) x := by
      have := (((hasDerivAt_id' x).div_const a).const_sub 1).neg
      exact this.congr_deriv (by ring)
    refine ((((hl.mul he).div_const b).add (he.div_const (a * b ^ 2))).const_mul 2).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [div_self ha.ne', sub_self, neg_zero, zero_mul, mul_zero, Real.exp_zero, zero_div,
    sub_zero]
  rw [show -b * a = -(a * b) by ring]
  field_simp
  ring
lemma pade (z : ℝ) (hz : 0 ≤ z) : 2 - z ≤ (2 + z) * Real.exp (-z) := by
  set φ : ℝ → ℝ := fun z => (2 + z) * Real.exp (-z) - (2 - z) with hφ
  have hder : ∀ x, HasDerivAt φ (1 - (1 + x) * Real.exp (-x)) x := by
    intro x
    have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-x) * (-1)) x := by
      simpa using (hasDerivAt_neg x).exp
    have := (((hasDerivAt_id' x).const_add 2).mul he).sub ((hasDerivAt_id' x).const_sub 2)
    exact this.congr_deriv (by ring)
  have hmono : MonotoneOn φ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hder x).continuousAt.continuousWithinAt)
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [(hder x).deriv]
    rw [interior_Ici] at hx
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-x) := Real.exp_pos _
    nlinarith
  have := hmono (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 hz) hz
  simp only [hφ, add_zero, neg_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at this
  linarith
lemma Ival_lower {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : 0 < b) : 2 / (b + 2 / a) ≤ Ival a b := by
  rw [Ival_formula ha hb.ne']
  set z := a * b with hz
  have hz0 : 0 < z := by positivity
  have hp := pade z hz0.le
  have e1 : 2 / (b + 2 / a) = 2 * a / (z + 2) := by
    rw [hz]; field_simp
  have e2 : 2 * (1 / b - (1 - Real.exp (-z)) / (a * b ^ 2))
      = 2 * a * (z - (1 - Real.exp (-z))) / z ^ 2 := by
    rw [hz]; field_simp
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  have := Real.exp_pos (-z)
  nlinarith [mul_pos ha hz0]
lemma Ival_upper {a : ℝ} (ha : 0 < a) {b : ℝ} (hb : 0 < b) : Ival a b ≤ 2 / b := by
  rw [Ival_formula ha hb.ne']
  have h1 : Real.exp (-(a * b)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : 0 ≤ (1 - Real.exp (-(a * b))) / (a * b ^ 2) := div_nonneg (by linarith) (by positivity)
  have h3 : 2 / b = 2 * (1 / b) := by ring
  rw [h3]
  nlinarith
lemma Ival_neg_half {a : ℝ} (ha : 0 < a) : Ival a (-1 / 2) ≤ a * Real.exp (a / 2) := by
  have hz : ∀ u, |0| + a ≤ |u| → tri a (u - 0) * Real.exp (-(-1 / 2) * |u|) = 0 := fun u hu => by
    rw [sub_zero, tri_eq_zero ha (by simpa using hu), zero_mul]
  have i1 : Integrable (fun u : ℝ => tri a u * Real.exp (-(-1 / 2) * |u|)) := by
    have := integrable_of_supp (a := |0| + a) (fun u => tri a (u - 0) * Real.exp (-(-1 / 2) * |u|))
      (by have := continuous_tri a; fun_prop) hz
    simpa using this
  have i2 : Integrable (fun u : ℝ => tri a u * Real.exp (a / 2)) :=
    (integrable_of_supp (a := a) (tri a) (continuous_tri a)
      (fun u hu => tri_eq_zero ha hu)).mul_const _
  calc Ival a (-1 / 2) = ∫ u : ℝ, tri a u * Real.exp (-(-1 / 2) * |u|) := rfl
    _ ≤ ∫ u : ℝ, tri a u * Real.exp (a / 2) := by
        refine integral_mono i1 i2 (fun u => ?_)
        rcases le_or_gt a |u| with h | h
        · simp only [tri_eq_zero ha h, zero_mul, le_refl]
        · have : 0 ≤ tri a u := le_max_left _ _
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) this
    _ = a * Real.exp (a / 2) := by rw [integral_mul_const, integral_tri ha]
lemma trivial_sum_le {a : ℝ} (ha : 0 < a) :
    ∑' k : ℕ, (1 / ((k : ℝ) + 1) - Ival a (2 * ((k : ℝ) + 1) + 1 / 2))
      ≤ Real.eulerMascheroniConstant + Real.log (5 / 4 + 1 / a) := by
  set α : ℝ := 1 / 4 + 1 / a with hα
  have hα0 : 0 < α := by positivity
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) - Ival a (2 * ((k : ℝ) + 1) + 1 / 2)
      ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + α) := by
    intro k
    have := Ival_lower ha (b := 2 * ((k : ℝ) + 1) + 1 / 2) (by positivity)
    have e : 2 / (2 * ((k : ℝ) + 1) + 1 / 2 + 2 / a) = 1 / ((k : ℝ) + 1 + α) := by
      rw [hα]; field_simp; ring
    linarith
  have hnn : ∀ k : ℕ, 0 ≤ 1 / ((k : ℝ) + 1) - Ival a (2 * ((k : ℝ) + 1) + 1 / 2) := by
    intro k
    have := Ival_upper ha (b := 2 * ((k : ℝ) + 1) + 1 / 2) (by positivity)
    have : 2 / (2 * ((k : ℝ) + 1) + 1 / 2) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  refine Real.tsum_le_of_sum_range_le hnn (fun N => ?_)
  have htel : ∑ k ∈ Finset.range N, (Real.log ((k : ℝ) + 1 + 1 + α) - Real.log ((k : ℝ) + 1 + α))
      = Real.log ((N : ℝ) + 1 + α) - Real.log (1 + α) := by
    have := Finset.sum_range_sub (fun k : ℕ => Real.log ((k : ℝ) + 1 + α)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at this
    exact this
  have hlogk : ∀ k : ℕ, Real.log ((k : ℝ) + 1 + 1 + α) - Real.log ((k : ℝ) + 1 + α)
      ≤ 1 / ((k : ℝ) + 1 + α) := by
    intro k
    have hp : (0 : ℝ) < (k : ℝ) + 1 + α := by positivity
    rw [← Real.log_div (by positivity) hp.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1 + 1 + α) / ((k : ℝ) + 1 + α) by
      positivity)
    have e : ((k : ℝ) + 1 + 1 + α) / ((k : ℝ) + 1 + α) - 1 = 1 / ((k : ℝ) + 1 + α) := by
      field_simp; ring
    linarith
  have hH : ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) = (harmonic N : ℝ) := by
    simp [harmonic]
  have hEM := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  unfold Real.eulerMascheroniSeq at hEM
  have hlogN : Real.log ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) + 1 + α) :=
    Real.log_le_log (by positivity) (by linarith)
  have h54 : 5 / 4 + 1 / a = 1 + α := by rw [hα]; ring
  calc ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - Ival a (2 * ((k : ℝ) + 1) + 1 / 2))
      ≤ ∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + α)) :=
        Finset.sum_le_sum (fun k _ => hle k)
    _ = (harmonic N : ℝ) - ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1 + α) := by
        rw [Finset.sum_sub_distrib, hH]
    _ ≤ (harmonic N : ℝ) - ∑ k ∈ Finset.range N,
          (Real.log ((k : ℝ) + 1 + 1 + α) - Real.log ((k : ℝ) + 1 + α)) := by
        gcongr with k
        exact hlogk k
    _ = (harmonic N : ℝ) - (Real.log ((N : ℝ) + 1 + α) - Real.log (1 + α)) := by rw [htel]
    _ ≤ Real.eulerMascheroniConstant + Real.log (5 / 4 + 1 / a) := by
        rw [h54]; linarith
theorem E2 {a : ℝ} (ha : 0 < a) :
    Ival a (-1 / 2) + ∑' k : ℕ, (1 / ((k : ℝ) + 1) - Ival a (2 * ((k : ℝ) + 1) + 1 / 2))
      - Real.eulerMascheroniConstant - Real.log π
      ≤ a * Real.exp (a / 2) + Real.log (5 / 4 + 1 / a) - Real.log π := by
  have h1 := Ival_neg_half ha
  have h2 := trivial_sum_le ha
  linarith
theorem zero_sum_bound {ι : Type*} [Countable ι] (γ : ι → ℝ)
    (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹) {a : ℝ} (ha : 0 < a) (hlog : a ≤ Real.log 2)
    (hC6 : ∀ t : ℝ, ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n)
      = 1 / (1 + t ^ 2) - ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2)
        + ∑' k : ℕ, tau k t - (Real.eulerMascheroniConstant + Real.log π) / 2) :
    ∑' i, fejer a (γ i) ≤ a * Real.exp (a / 2) + Real.log (5 / 4 + 1 / a) - Real.log π := by
  rw [E1 γ hγ ha hlog hC6]
  exact E2 ha
lemma integrable_tri_shift_mul {a : ℝ} (ha : 0 < a) (c : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun u : ℝ => tri a (u - c) * φ u) :=
  integrable_of_supp (a := |c| + a) _ (by have := continuous_tri a; fun_prop)
    (fun u hu => by rw [tri_shift_zero ha hu, zero_mul])
lemma integral_tri_shift {a : ℝ} (ha : 0 < a) (c : ℝ) : ∫ u : ℝ, tri a (u - c) = a := by
  rw [integral_sub_right_eq_self (fun u => tri a u) c, integral_tri ha]
lemma integral_tri_shift_moment {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ u : ℝ, tri a (u - c) * (u - c) = 0 := by
  rw [integral_sub_right_eq_self (fun u => tri a u * u) c]
  have h := integral_neg_eq_self (fun u : ℝ => tri a u * u) volume
  simp only [tri_neg, mul_neg, integral_neg] at h
  linarith
theorem E4_main {a : ℝ} (ha : 0 < a) (c : ℝ) :
    a * Real.exp (c / 2) ≤ ∫ u : ℝ, tri a (u - c) * Real.exp (1 / 2 * u) := by
  have i1 : Integrable (fun u : ℝ => tri a (u - c) * (Real.exp (c / 2) * (1 + (u - c) / 2))) :=
    integrable_tri_shift_mul ha c (by fun_prop)
  have i2 := integrable_tri_shift_mul ha c (φ := fun u => Real.exp (1 / 2 * u)) (by fun_prop)
  calc a * Real.exp (c / 2)
      = ∫ u : ℝ, tri a (u - c) * (Real.exp (c / 2) * (1 + (u - c) / 2)) := by
        have e : (fun u : ℝ => tri a (u - c) * (Real.exp (c / 2) * (1 + (u - c) / 2)))
            = fun u => Real.exp (c / 2) * tri a (u - c) +
                (Real.exp (c / 2) / 2) * (tri a (u - c) * (u - c)) := by
          ext u; ring
        rw [e, integral_add ((integrable_tri_shift_mul ha c (φ := fun _ => 1) continuous_const
            |>.const_mul (Real.exp (c / 2))).congr (ae_of_all _ (fun u => by simp)))
          ((integrable_tri_shift_mul ha c (φ := fun u => u - c) (by fun_prop)).const_mul _),
          integral_const_mul, integral_const_mul, integral_tri_shift ha c,
          integral_tri_shift_moment ha c]
        ring
    _ ≤ ∫ u : ℝ, tri a (u - c) * Real.exp (1 / 2 * u) := by
        refine integral_mono i1 i2 (fun u => ?_)
        have h0 : 0 ≤ tri a (u - c) := le_max_left _ _
        refine mul_le_mul_of_nonneg_left ?_ h0
        have : Real.exp (1 / 2 * u) = Real.exp (c / 2) * Real.exp ((u - c) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp ((u - c) / 2)]
theorem E4_trivial {a c : ℝ} (ha : 0 < a) (hac : a < c) :
    ∑' k : ℕ, ∫ u : ℝ, tri a (u - c) * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * u)
      ≤ a * Real.exp (-(5 / 2) * (c - a)) / (1 - Real.exp (-2 * (c - a))) := by
  set y := c - a with hy
  have hy0 : 0 < y := by rw [hy]; linarith
  set r := Real.exp (-2 * y) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; linarith
  have hterm : ∀ k : ℕ, ∫ u : ℝ, tri a (u - c) * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * u)
      ≤ a * Real.exp (-(5 / 2) * y) * r ^ k := by
    intro k
    have hb : 0 < 2 * ((k : ℝ) + 1) + 1 / 2 := by positivity
    calc ∫ u : ℝ, tri a (u - c) * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * u)
        ≤ ∫ u : ℝ, tri a (u - c) * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * y) := by
          refine integral_mono (integrable_tri_shift_mul ha c (by fun_prop))
            (integrable_tri_shift_mul ha c continuous_const) (fun u => ?_)
          rcases le_or_gt a |u - c| with h | h
          · simp only [tri_eq_zero ha h, zero_mul, le_refl]
          · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (le_max_left _ _)
            have : y ≤ u := by rw [hy]; linarith [neg_abs_le (u - c)]
            nlinarith
      _ = a * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * y) := by
          rw [integral_mul_const, integral_tri_shift ha c]
      _ = a * Real.exp (-(5 / 2) * y) * r ^ k := by
          rw [hr, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hs : Summable fun k : ℕ => a * Real.exp (-(5 / 2) * y) * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hnn : ∀ k : ℕ, 0 ≤ ∫ u : ℝ, tri a (u - c) * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * u) :=
    fun k => integral_nonneg (fun u => mul_nonneg (le_max_left _ _) (Real.exp_pos _).le)
  calc ∑' k : ℕ, ∫ u : ℝ, tri a (u - c) * Real.exp (-(2 * ((k : ℝ) + 1) + 1 / 2) * u)
      ≤ ∑' k : ℕ, a * Real.exp (-(5 / 2) * y) * r ^ k :=
        (Summable.of_nonneg_of_le hnn hterm hs).tsum_le_tsum hterm hs
    _ = a * Real.exp (-(5 / 2) * y) / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
end U63F
end U63Fsec
namespace U63
open Real Finset
lemma five_fourths_le_four_div_pi : (5 / 4 : ℝ) ≤ 4 / π := by
  rw [le_div_iff₀ pi_pos]
  have := pi_lt_d2
  norm_num at this
  linarith
lemma cell (r s k : ℕ) (hk : 2 ^ k ≤ r)
    (hnum : 16 * ((s : ℝ) - r) ^ 2 ≤ 25 * r * (k * 0.6931471803 + 1 - 2 ^ k / r) ^ 2)
    (hrs : r ≤ s) :
    ∀ x : ℝ, (r : ℝ) ≤ x → x < s → x - 4 / π * √x * log x < r := by
  intro x hrx hxs
  have hk' : (2 : ℝ) ^ k ≤ r := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le h2k hk'
  have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  set ℓ : ℝ := k * 0.6931471803 + 1 - 2 ^ k / r with hℓdef
  have hq : (2 : ℝ) ^ k / r ≤ 1 := by rw [div_le_one hr0]; exact hk'
  have hℓ0 : 0 ≤ ℓ := by
    have : (0 : ℝ) ≤ k * 0.6931471803 := by positivity
    linarith
  have hℓ : ℓ ≤ log r := by
    have hsplit : log r = k * log 2 + log (r / 2 ^ k) := by
      rw [log_div hr0.ne' h2k.ne', log_pow]; ring
    have h1 := one_sub_inv_le_log_of_pos (div_pos hr0 h2k)
    rw [inv_div] at h1
    have h2 : (k : ℝ) * 0.6931471803 ≤ k * log 2 := by
      have := log_two_gt_d9
      gcongr
    rw [hsplit]
    linarith
  have hsq : (4 * ((s : ℝ) - r)) ^ 2 ≤ (5 * √r * ℓ) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_sqrt hr0.le]
    nlinarith
  have hstep : 4 * ((s : ℝ) - r) ≤ 5 * √r * ℓ :=
    (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 hsq
  have hlog : ℓ ≤ log x := hℓ.trans (log_le_log hr0 hrx)
  have hmono : 5 / 4 * √r * ℓ ≤ 4 / π * √x * log x := by
    have := five_fourths_le_four_div_pi
    gcongr
  linarith
lemma step (r s k : ℕ) (hp : r.Prime) (hk : 2 ^ k ≤ r)
    (hnum : 16 * ((s : ℝ) - r) ^ 2 ≤ 25 * r * (k * 0.6931471803 + 1 - 2 ^ k / r) ^ 2)
    (hrs : r ≤ s) (x : ℝ) (hrx : (r : ℝ) ≤ x) (hxs : x < s) :
    ∃ p : ℕ, p.Prime ∧ x - 4 / π * √x * log x < p ∧ (p : ℝ) ≤ x :=
  ⟨r, hp, cell r s k hk hnum hrs x hrx hxs, hrx⟩
theorem F1 : ∀ x : ℝ, 2 ≤ x → x < 1024 →
    ∃ p : ℕ, p.Prime ∧ x - 4 / Real.pi * Real.sqrt x * Real.log x < p ∧ (p : ℝ) ≤ x := by
  intro x h0 hend
  rcases lt_or_ge x 3 with h | h1
  · exact step 2 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 5 with h | h2
  · exact step 3 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 7 with h | h3
  · exact step 5 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 13 with h | h4
  · exact step 7 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 23 with h | h5
  · exact step 13 23 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 41 with h | h6
  · exact step 23 41 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 67 with h | h7
  · exact step 41 67 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 109 with h | h8
  · exact step 67 109 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 167 with h | h9
  · exact step 109 167 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 241 with h | h10
  · exact step 167 241 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 337 with h | h11
  · exact step 241 337 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 467 with h | h12
  · exact step 337 467 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 619 with h | h13
  · exact step 467 619 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  rcases lt_or_ge x 811 with h | h14
  · exact step 619 811 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
  exact step 811 1024 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
      (by push_cast; linarith) (by push_cast; linarith)
theorem G1 (h : ∀ x : ℝ, 1024 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x - 5 / 4 * Real.sqrt x * Real.log x < p ∧ (p : ℝ) < x) :
    ∀ x : ℝ, 2 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x - 4 / Real.pi * Real.sqrt x * Real.log x < p ∧ (p : ℝ) ≤ x := by
  intro x hx
  rcases lt_or_ge x 1024 with h1 | h1
  · exact F1 x hx h1
  · obtain ⟨p, hp, hlo, hhi⟩ := h x h1
    refine ⟨p, hp, ?_, hhi.le⟩
    have h0 : 0 ≤ √x * log x := mul_nonneg (sqrt_nonneg _) (log_nonneg (by linarith))
    have h2 := mul_le_mul_of_nonneg_right five_fourths_le_four_div_pi h0
    simp only [mul_assoc] at h2 hlo ⊢
    linarith
noncomputable def dl (x : ℝ) : ℝ := 5 / 4 * log x / √x
lemma sqrt_1024 : √(1024 : ℝ) = 32 := by
  rw [show (1024 : ℝ) = 32 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
lemma log_1024 : log (1024 : ℝ) = 10 * log 2 := by
  rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, log_pow]; norm_num
lemma exp_le_three_pow (n : ℕ) : exp n ≤ 3 ^ n := by
  rw [← exp_one_pow]
  have h := exp_one_lt_d9
  norm_num at h
  exact pow_le_pow_left₀ (exp_pos 1).le (by linarith) n
lemma exp_two_le : exp 2 ≤ 1024 := by
  have := exp_le_three_pow 2; norm_num at this; linarith
lemma log_div_sqrt_le (x : ℝ) (hx : 1024 ≤ x) : log x / √x ≤ 10 * log 2 / 32 := by
  have h := log_div_sqrt_antitoneOn (a := 1024) (b := x) (Set.mem_Ici.2 exp_two_le)
    (Set.mem_Ici.2 (exp_two_le.trans hx)) hx
  simp only at h
  rwa [sqrt_1024, log_1024] at h
lemma dl_pos (x : ℝ) (hx : 1 < x) : 0 < dl x := by
  unfold dl
  have := log_pos hx
  have : 0 < √x := sqrt_pos.2 (by linarith)
  positivity
lemma dl_le (x : ℝ) (hx : 1024 ≤ x) : dl x ≤ 271 / 1000 := by
  have h := log_div_sqrt_le x hx
  have h2 := log_two_lt_d9
  norm_num at h2
  unfold dl
  rw [mul_div_assoc]
  nlinarith
lemma log_inv_dl (x : ℝ) (hx : 1 < x) : log (1 / dl x) = log x / 2 - log (5 * log x / 4) := by
  have hL := log_pos hx
  have hs : 0 < √x := sqrt_pos.2 (by linarith)
  rw [one_div, dl, inv_div, log_div hs.ne' (by positivity), log_sqrt (by linarith)]
  congr 2
  ring
lemma one_le_log_pi : 1 ≤ log π := by
  have h := exp_one_lt_d9
  norm_num at h
  have h3 := pi_gt_three
  rw [← log_exp 1]
  exact log_le_log (exp_pos 1) (by linarith)
lemma zero_const_le (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 271 / 1000) :
    log 2 - log π + log (1 + 5 * δ / 8) + δ / 2 * exp (δ / 4) ≤ 8 / 1000 := by
  have h1 := one_le_log_pi
  have h2 := log_two_lt_d9
  norm_num at h2
  have h3 : log (1 + 5 * δ / 8) ≤ 5 * δ / 8 := by
    have := log_le_sub_one_of_pos (show 0 < 1 + 5 * δ / 8 by positivity); linarith
  have h4 : exp (δ / 4) ≤ 1 / (1 - δ / 4) :=
    exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  have h5 : δ / 2 * exp (δ / 4) ≤ δ / 2 * (1 / (1 - δ / 4)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : δ / 2 * (1 / (1 - δ / 4)) ≤ 1454 / 10000 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith
lemma main_term_ge (x : ℝ) (hx : 1 < x) :
    5 / 8 * log x * (1 - dl x / 4) ≤ dl x / 2 * √x * exp (-(dl x) / 4) := by
  have hL := log_pos hx
  have hs : 0 < √x := sqrt_pos.2 (by linarith)
  have he : 1 - dl x / 4 ≤ exp (-(dl x) / 4) := by
    have := add_one_le_exp (-(dl x) / 4); linarith
  have hid : dl x / 2 * √x = 5 / 8 * log x := by
    unfold dl; field_simp; ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left he (by positivity)
lemma x_dl_eq (x : ℝ) (hx : 0 < x) : x * dl x = 5 / 4 * √x * log x := by
  have hs : 0 < √x := sqrt_pos.2 hx
  unfold dl
  calc x * (5 / 4 * log x / √x) = 5 / 4 * log x * (x / √x) := by ring
    _ = 5 / 4 * √x * log x := by rw [div_sqrt]; ring
lemma x_exp_neg_dl_ge (x : ℝ) (hx : 0 < x) :
    x - 5 / 4 * √x * log x ≤ x * exp (-dl x) := by
  have := add_one_le_exp (-dl x)
  have h := x_dl_eq x hx
  nlinarith
lemma x_exp_neg_dl_ge_740 (x : ℝ) (hx : 1024 ≤ x) : 740 ≤ x * exp (-dl x) := by
  have := add_one_le_exp (-dl x)
  have h := dl_le x hx
  nlinarith
lemma dl_side (x : ℝ) (hx : 1024 ≤ x) :
    0 < dl x ∧ dl x < 2 * log 2 ∧ dl x ≤ 1 / 2 ∧ dl x < log x ∧ 2 ≤ x * exp (-dl x) := by
  have h := dl_le x hx
  have h2 := log_two_gt_d9
  norm_num at h2
  have hl : log 2 < log x := log_lt_log (by norm_num) (by linarith)
  have h740 := x_exp_neg_dl_ge_740 x hx
  refine ⟨dl_pos x (by linarith), by linarith, by linarith, by linarith, by linarith⟩
lemma triv_le (δ y : ℝ) (hδ : δ ≤ 271 / 1000) (hy : 740 ≤ y) :
    δ * y ^ (-5 / 2 : ℝ) ≤ 1 / 10 ^ 6 := by
  have hy0 : 0 < y := by linarith
  have h1 : y ^ (2 : ℝ) ≤ y ^ (5 / 2 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : y ^ (2 : ℝ) = y ^ 2 := by norm_cast
  have h3 : (740 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy 2
  have h4 : 0 < y ^ (5 / 2 : ℝ) := rpow_pos_of_pos hy0 _
  rw [show (-5 / 2 : ℝ) = -(5 / 2) by norm_num, rpow_neg hy0.le, ← div_eq_mul_inv,
    div_le_div_iff₀ h4 (by norm_num)]
  rw [h2] at h1
  nlinarith
lemma margin (L δ U : ℝ) (hL : 10 * log 2 ≤ L) (hδ : δ ≤ 271 / 1000) (hU : U ≤ 141 / 100) :
    0 < 5 / 8 * L * (1 - δ / 4) - (L / 2 - log (5 * L / 4) + 8 / 1000) - U - 1 / 10 ^ 6 := by
  have h2 := log_two_gt_d9
  norm_num at h2
  have hL0 : 0 ≤ L := by linarith
  have h8 : log 8 ≤ log (5 * L / 4) := log_le_log (by norm_num) (by linarith)
  have hl8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have hm : 5 / 8 * L * (1 - 271 / 1000 / 4) ≤ 5 / 8 * L * (1 - δ / 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  linarith
theorem E6_margin (x : ℝ) (hx : 1024 ≤ x) (Z PP T : ℝ)
    (hZ : Z ≤ log (1 / dl x) + log 2 - log π + log (1 + 5 * dl x / 8) + dl x / 2 * exp (dl x / 4))
    (hPP : PP ≤ 141 / 100) (hT : T ≤ dl x * (x * exp (-dl x)) ^ (-5 / 2 : ℝ)) :
    0 < dl x / 2 * √x * exp (-(dl x) / 4) - Z - PP - T := by
  obtain ⟨hd0, -, -, -, -⟩ := dl_side x hx
  have hd := dl_le x hx
  have hm := main_term_ge x (by linarith)
  have hz := zero_const_le (dl x) hd0 hd
  have hli := log_inv_dl x (by linarith)
  have ht := triv_le (dl x) _ hd (x_exp_neg_dl_ge_740 x hx)
  have hL : 10 * log 2 ≤ log x := by
    rw [← log_1024]; exact log_le_log (by norm_num) hx
  have := margin (log x) (dl x) PP hL hd hPP
  linarith
lemma inv_sq_sum_aux (n : ℕ) :
    ∑ k ∈ Icc 3 (n + 2), 1 / (k : ℝ) ^ 2 ≤ 2 / 5 - 2 / (2 * ((n : ℝ) + 2) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, sum_Icc_succ_top (by omega)]
    push_cast at ih ⊢
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : 1 / ((n : ℝ) + 2 + 1) ^ 2 ≤
        2 / (2 * ((n : ℝ) + 2) + 1) - 2 / (2 * ((n : ℝ) + 1 + 2) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith
lemma inv_sq_sum (K : ℕ) : ∑ k ∈ Icc 3 K, 1 / (k : ℝ) ^ 2 ≤ 2 / 5 := by
  rcases lt_or_ge K 2 with h | h
  · rw [Icc_eq_empty (by omega)]; norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, K = n + 2 := ⟨K - 2, by omega⟩
    have := inv_sq_sum_aux n
    have : (0 : ℝ) ≤ 2 / (2 * ((n : ℝ) + 2) + 1) := by positivity
    linarith
lemma sum_inv_le_log (K : ℕ) : ∑ k ∈ Icc 2 K, 1 / (k : ℝ) ≤ log K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have h := harmonic_le_one_add_log K
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    rw [← insert_Icc_add_one_left_eq_Icc hK, sum_insert (by simp)] at h
    simp only [Nat.cast_one, inv_one, Nat.reduceAdd] at h
    simp only [one_div]
    linarith
lemma rpow_inv_ge (a y : ℝ) (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) (h : a ^ n ≤ y) :
    a ≤ y ^ ((1 : ℝ) / n) := by
  have := rpow_le_rpow (pow_nonneg ha n) h (by positivity : 0 ≤ (1 : ℝ) / n)
  rwa [← rpow_natCast, ← rpow_mul ha, mul_one_div_cancel (by exact_mod_cast hn),
    rpow_one] at this
lemma sum_rpow_le (x : ℝ) (hx : 1 ≤ x) (K : ℕ) :
    ∑ k ∈ Icc 2 K, x ^ ((1 : ℝ) / k) / (k : ℝ) ^ 2 ≤ √x / 4 + x ^ ((1 : ℝ) / 3) * (2 / 5) := by
  have h0 : 0 ≤ √x / 4 + x ^ ((1 : ℝ) / 3) * (2 / 5) := by positivity
  rcases lt_or_ge K 2 with h | h
  · rw [Icc_eq_empty (by omega)]; simpa using h0
  · rw [← insert_Icc_add_one_left_eq_Icc h, sum_insert (by simp)]
    have h2 : x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ) ^ 2 = √x / 4 := by
      rw [sqrt_eq_rpow]; norm_num
    rw [h2]
    have h3 : ∑ k ∈ Icc (2 + 1) K, x ^ ((1 : ℝ) / k) / (k : ℝ) ^ 2 ≤
        ∑ k ∈ Icc 3 K, x ^ ((1 : ℝ) / 3) * (1 / (k : ℝ) ^ 2) := by
      apply sum_le_sum
      intro k hk
      have hk3 : (3 : ℝ) ≤ k := by
        have := (mem_Icc.1 hk).1; exact_mod_cast this
      rw [mul_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply rpow_le_rpow_of_exponent_le hx
      exact one_div_le_one_div_of_le (by norm_num) hk3
    rw [← mul_sum] at h3
    have h4 := inv_sq_sum K
    have h5 : x ^ ((1 : ℝ) / 3) * ∑ k ∈ Icc 3 K, 1 / (k : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 3) * (2 / 5) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
lemma L_sq_div_sqrt_le (x : ℝ) (hx : 1024 ≤ x) : log x ^ 2 / √x ≤ 1502 / 1000 := by
  have e4 : exp ((1 / 4 : ℝ)⁻¹) ≤ 1024 := by
    have := exp_le_three_pow 4; norm_num at this ⊢; linarith
  have h := log_div_self_rpow_antitoneOn (a := 1 / 4) (by norm_num) (Set.mem_Ici.2 e4)
    (Set.mem_Ici.2 (e4.trans hx)) hx
  simp only at h
  have hq := rpow_inv_ge (5656 / 1000) 1024 4 (by norm_num) (by norm_num) (by norm_num)
  rw [Nat.cast_ofNat] at hq
  have h2 := log_two_lt_d9
  norm_num at h2
  have hv : log 1024 / (1024 : ℝ) ^ (1 / 4 : ℝ) ≤ 10 * 0.6931471808 / (5656 / 1000) := by
    rw [log_1024]
    exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) hq
  have hx0 : 0 < x := by linarith
  have hpos : 0 ≤ log x / x ^ (1 / 4 : ℝ) :=
    div_nonneg (log_nonneg (by linarith)) (rpow_nonneg hx0.le _)
  have hsq : (log x / x ^ (1 / 4 : ℝ)) ^ 2 = log x ^ 2 / √x := by
    rw [div_pow, ← rpow_natCast (x ^ (1 / 4 : ℝ)), ← rpow_mul hx0.le, sqrt_eq_rpow]
    norm_num
  rw [← hsq]
  calc (log x / x ^ (1 / 4 : ℝ)) ^ 2 ≤ (10 * 0.6931471808 / (5656 / 1000)) ^ 2 :=
        pow_le_pow_left₀ hpos (h.trans hv) 2
    _ ≤ 1502 / 1000 := by norm_num
lemma L_sq_cube_le (x : ℝ) (hx : 1024 ≤ x) :
    log x ^ 2 * x ^ ((1 : ℝ) / 3) / x ≤ 474 / 1000 := by
  have e3 : exp ((1 / 3 : ℝ)⁻¹) ≤ 1024 := by
    have := exp_le_three_pow 3; norm_num at this ⊢; linarith
  have h := log_div_self_rpow_antitoneOn (a := 1 / 3) (by norm_num) (Set.mem_Ici.2 e3)
    (Set.mem_Ici.2 (e3.trans hx)) hx
  simp only at h
  have hq := rpow_inv_ge (1007 / 100) 1024 3 (by norm_num) (by norm_num) (by norm_num)
  rw [Nat.cast_ofNat] at hq
  have h2 := log_two_lt_d9
  norm_num at h2
  have hv : log 1024 / (1024 : ℝ) ^ (1 / 3 : ℝ) ≤ 10 * 0.6931471808 / (1007 / 100) := by
    rw [log_1024]
    exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) hq
  have hx0 : 0 < x := by linarith
  set c := x ^ ((1 : ℝ) / 3) with hcdef
  have hc0 : 0 < c := rpow_pos_of_pos hx0 _
  have hc3 : c ^ 3 = x := by
    rw [hcdef, ← rpow_natCast, ← rpow_mul hx0.le]; norm_num
  have hpos : 0 ≤ log x / c := div_nonneg (log_nonneg (by linarith)) hc0.le
  have hsq : log x ^ 2 * c / x = (log x / c) ^ 2 := by
    calc log x ^ 2 * c / x = log x ^ 2 * c / c ^ 3 := by rw [hc3]
      _ = (log x / c) ^ 2 := by field_simp
  rw [hsq]
  calc (log x / c) ^ 2 ≤ (10 * 0.6931471808 / (1007 / 100)) ^ 2 :=
        pow_le_pow_left₀ hpos (h.trans hv) 2
    _ ≤ 474 / 1000 := by norm_num
lemma log_10_le : log (10 : ℝ) ≤ 3 * log 2 + 1 / 4 := by
  have h1 : log (10 : ℝ) = log 8 + log (5 / 4) := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have h3 := log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
  linarith
lemma log_L_le (L : ℝ) (hL : 10 * log 2 ≤ L) :
    log (L / log 2) ≤ log 10 + L / (10 * log 2) - 1 := by
  have hl2 := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hL0 : 0 < L := by linarith
  have h1 : L / log 2 = 10 * (L / (10 * log 2)) := by field_simp
  rw [h1, log_mul (by norm_num) (by positivity)]
  have := log_le_sub_one_of_pos (show 0 < L / (10 * log 2) by positivity)
  linarith
theorem PP_le (x : ℝ) (hx : 1024 ≤ x) (K : ℕ) (hK : (2 : ℝ) ^ K ≤ x) :
    exp (dl x / 2) / √x * log x *
      ∑ k ∈ Icc 2 K, (dl x * x ^ ((1 : ℝ) / k) / k + 1) / k ≤ 141 / 100 := by
  have hx0 : 0 < x := by linarith
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  norm_num at hl2 hl2'
  have hL : 10 * log 2 ≤ log x := by rw [← log_1024]; exact log_le_log (by norm_num) hx
  have hLx : 0 ≤ log x := by linarith
  have hd0 : 0 ≤ dl x := (dl_pos x (by linarith)).le
  have hd := dl_le x hx
  have hsplit : ∑ k ∈ Icc 2 K, (dl x * x ^ ((1 : ℝ) / k) / k + 1) / k =
      dl x * ∑ k ∈ Icc 2 K, x ^ ((1 : ℝ) / k) / (k : ℝ) ^ 2 + ∑ k ∈ Icc 2 K, 1 / (k : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have : (k : ℝ) ≠ 0 := by
      have := (mem_Icc.1 hk).1
      have : (2 : ℝ) ≤ k := by exact_mod_cast this
      positivity
    field_simp
  have hKlog : log K ≤ log (log x / log 2) := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0, Nat.cast_zero, log_zero]
      exact log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
    · apply log_le_log (by exact_mod_cast h0)
      rw [le_div_iff₀ (by linarith), ← log_pow]
      exact log_le_log (by positivity) hK
  have hS : ∑ k ∈ Icc 2 K, (dl x * x ^ ((1 : ℝ) / k) / k + 1) / k ≤
      dl x * (√x / 4 + x ^ ((1 : ℝ) / 3) * (2 / 5)) +
        (log 10 + log x / (10 * log 2) - 1) := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left (sum_rpow_le x (by linarith) K) hd0
    have h2 := sum_inv_le_log K
    have h3 := log_L_le (log x) hL
    linarith
  have hE : exp (dl x / 2) ≤ 2000 / 1729 := by
    have := exp_bound_div_one_sub_of_interval (show 0 ≤ dl x / 2 by positivity)
      (show dl x / 2 < 1 by linarith)
    calc exp (dl x / 2) ≤ 1 / (1 - dl x / 2) := this
      _ ≤ 2000 / 1729 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hs0 : 0 < √x := sqrt_pos.2 hx0
  have hpref : 0 ≤ exp (dl x / 2) / √x * log x := by positivity
  have hid : exp (dl x / 2) / √x * log x * (dl x * (√x / 4 + x ^ ((1 : ℝ) / 3) * (2 / 5)) +
        (log 10 + log x / (10 * log 2) - 1)) =
      exp (dl x / 2) * (5 / 16 * (log x ^ 2 / √x) +
        1 / 2 * (log x ^ 2 * x ^ ((1 : ℝ) / 3) / x) +
        log x / √x * (log 10 - 1) + log x ^ 2 / √x / (10 * log 2)) := by
    have hxs : x = √x ^ 2 := (sq_sqrt hx0.le).symm
    unfold dl
    set c := x ^ ((1 : ℝ) / 3)
    set L := log x
    set s := √x
    rw [hxs]
    field_simp
    ring
  have hb1 := L_sq_div_sqrt_le x hx
  have hb2 := L_sq_cube_le x hx
  have hb3 : log x / √x ≤ 21661 / 100000 := by
    have := log_div_sqrt_le x hx; linarith
  have h10 := log_10_le
  have h10' : 1 ≤ log (10 : ℝ) := by
    have := one_le_log_pi
    have := log_le_log pi_pos (show π ≤ 10 by linarith [pi_lt_d2])
    linarith
  have hq0 : 0 ≤ log x / √x := by positivity
  have hb4 : log x / √x * (log 10 - 1) ≤ 21661 / 100000 * (13295 / 10000) :=
    mul_le_mul hb3 (by linarith) (by linarith) (by norm_num)
  have hb5 : log x ^ 2 / √x / (10 * log 2) ≤
      1502 / 1000 / (10 * (6931471803 / 10000000000)) :=
    div_le_div₀ (by norm_num) hb1 (by norm_num) (by linarith)
  have hB0 : 0 ≤ 5 / 16 * (log x ^ 2 / √x) + 1 / 2 * (log x ^ 2 * x ^ ((1 : ℝ) / 3) / x) +
      log x / √x * (log 10 - 1) + log x ^ 2 / √x / (10 * log 2) := by
    have : 0 ≤ log x / √x * (log 10 - 1) := mul_nonneg hq0 (by linarith)
    have : 0 ≤ log x ^ 2 * x ^ ((1 : ℝ) / 3) / x := by positivity
    have : 0 ≤ log x ^ 2 / √x / (10 * log 2) := by positivity
    have : 0 ≤ log x ^ 2 / √x := by positivity
    linarith
  calc exp (dl x / 2) / √x * log x * ∑ k ∈ Icc 2 K, (dl x * x ^ ((1 : ℝ) / k) / k + 1) / k
      ≤ exp (dl x / 2) / √x * log x * (dl x * (√x / 4 + x ^ ((1 : ℝ) / 3) * (2 / 5)) +
        (log 10 + log x / (10 * log 2) - 1)) := mul_le_mul_of_nonneg_left hS hpref
    _ = _ := hid
    _ ≤ 2000 / 1729 * (5 / 16 * (1502 / 1000) + 1 / 2 * (474 / 1000) +
        21661 / 100000 * (13295 / 10000) + 1502 / 1000 / (10 * (6931471803 / 10000000000))) := by
      apply mul_le_mul hE _ hB0 (by norm_num)
      linarith
    _ ≤ 141 / 100 := by norm_num
theorem E6_margin_PP (x : ℝ) (hx : 1024 ≤ x) (K : ℕ) (hK : (2 : ℝ) ^ K ≤ x) (Z T : ℝ)
    (hZ : Z ≤ log (1 / dl x) + log 2 - log π + log (1 + 5 * dl x / 8) + dl x / 2 * exp (dl x / 4))
    (hT : T ≤ dl x * (x * exp (-dl x)) ^ (-5 / 2 : ℝ)) :
    0 < dl x / 2 * √x * exp (-(dl x) / 4) - Z -
      exp (dl x / 2) / √x * log x * ∑ k ∈ Icc 2 K, (dl x * x ^ ((1 : ℝ) / k) / k + 1) / k - T :=
  E6_margin x hx Z _ T hZ (PP_le x hx K hK) hT
end U63
namespace U64
open Real Finset U63F
lemma tri_le_one {a : ℝ} (ha : 0 < a) (u : ℝ) : tri a u ≤ 1 := by
  unfold tri
  have : 0 ≤ |u| / a := by positivity
  exact max_le (by norm_num) (by linarith)
lemma tri_nonneg (a u : ℝ) : 0 ≤ tri a u := le_max_left _ _
lemma tri_ne_zero_window {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) {n : ℕ} (hn : 0 < n)
    (h : tri (δ / 2) (log n - (log x - δ / 2)) ≠ 0) :
    x * exp (-δ) < n ∧ (n : ℝ) < x := by
  have hlt : |log n - (log x - δ / 2)| < δ / 2 := by
    by_contra h'
    exact h (tri_eq_zero (by linarith) (not_lt.1 h'))
  rw [abs_lt] at hlt
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [← log_lt_log_iff (by positivity) hn', log_mul hx.ne' (exp_pos _).ne', log_exp]
    linarith
  · rw [← log_lt_log_iff hn' hx]
    linarith
lemma card_le_of_window (t : Finset ℕ) (A B : ℝ) (hAB : A ≤ B)
    (h : ∀ m ∈ t, A < m ∧ (m : ℝ) < B) : (t.card : ℝ) ≤ B - A + 1 := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]
    linarith
  have hsub : t ⊆ Icc (t.min' hne) (t.max' hne) := fun m hm =>
    mem_Icc.2 ⟨min'_le _ _ hm, le_max' _ _ hm⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hle : t.min' hne ≤ t.max' hne := min'_le _ _ (max'_mem _ _)
  have h1 : ((t.max' hne + 1 - t.min' hne : ℕ) : ℝ) = (t.max' hne : ℝ) + 1 - t.min' hne := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hlo := (h _ (min'_mem t hne)).1
  have hhi := (h _ (max'_mem t hne)).2
  have : (t.card : ℝ) ≤ ((t.max' hne + 1 - t.min' hne : ℕ) : ℝ) := by exact_mod_cast hc
  linarith
lemma kpow_count (x δ : ℝ) (hx : 0 < x) (hδ : 0 ≤ δ) (k : ℕ) (hk : k ≠ 0) (t : Finset ℕ)
    (h : ∀ m ∈ t, x * exp (-δ) < ((m ^ k : ℕ) : ℝ) ∧ ((m ^ k : ℕ) : ℝ) < x) :
    (t.card : ℝ) ≤ δ * x ^ ((1 : ℝ) / k) / k + 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  set B := x ^ ((1 : ℝ) / k) with hB
  set A := (x * exp (-δ)) ^ ((1 : ℝ) / k) with hA
  have hAe : A = B * exp (-δ * (1 / k)) := by
    rw [hA, hB, mul_rpow hx.le (exp_pos _).le, ← exp_mul]
  have hroot : ∀ m : ℕ, ((m ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / k) = m := by
    intro m
    push_cast
    rw [one_div]
    exact pow_rpow_inv_natCast (Nat.cast_nonneg _) hk
  have hmono : ∀ u v : ℝ, 0 ≤ u → u < v → u ^ ((1 : ℝ) / k) < v ^ ((1 : ℝ) / k) :=
    fun u v hu huv => rpow_lt_rpow hu huv (by positivity)
  have hwin : ∀ m ∈ t, A < m ∧ (m : ℝ) < B := by
    intro m hm
    obtain ⟨h1, h2⟩ := h m hm
    refine ⟨?_, ?_⟩
    · rw [← hroot m]; exact hmono _ _ (by positivity) h1
    · rw [← hroot m]; exact hmono _ _ (Nat.cast_nonneg _) h2
  have hB0 : 0 ≤ B := by positivity
  have hdk : 0 ≤ δ * (1 / k) := by positivity
  have hAB : A ≤ B := by
    rw [hAe]
    exact mul_le_of_le_one_right hB0 (exp_le_one_iff.2 (by linarith))
  have hc := card_le_of_window t A B hAB hwin
  have he : 1 - δ * (1 / k) ≤ exp (-δ * (1 / k)) := by
    have := add_one_le_exp (-δ * (1 / k)); linarith
  have h3 : B * (1 - δ * (1 / k)) ≤ B * exp (-δ * (1 / k)) := mul_le_mul_of_nonneg_left he hB0
  have e4 : δ * B / k = B * (δ * (1 / k)) := by ring
  rw [hAe] at hc
  linarith
lemma two_pow_log_le (x : ℝ) (hx : 1 ≤ x) : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x := by
  have h0 : ⌊x⌋₊ ≠ 0 := by
    have := Nat.floor_pos.2 hx
    omega
  have h1 := Nat.pow_log_le_self 2 h0
  have h2 : ((2 ^ (Nat.log 2 ⌊x⌋₊) : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
  push_cast at h2
  exact h2.trans (Nat.floor_le (by linarith))
theorem E5 (x δ : ℝ) (hx : 1 ≤ x) (hδ : 0 < δ)
    (hnp : ∀ p : ℕ, p.Prime → x * exp (-δ) < p → (p : ℝ) < x → False) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        tri (δ / 2) (log n - (log x - δ / 2))
      ≤ exp (δ / 2) / √x * log x *
        ∑ k ∈ Icc 2 (Nat.log 2 ⌊x⌋₊), (δ * x ^ ((1 : ℝ) / k) / k + 1) / k := by
  classical
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ log x := log_nonneg hx
  set K := Nat.log 2 ⌊x⌋₊ with hK
  set N := ⌊x⌋₊ with hN
  set F : ℕ → ℝ := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        tri (δ / 2) (log n - (log x - δ / 2)) with hF
  have hF0 : ∀ n, 0 ≤ F n := fun n =>
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (rpow_nonneg (Nat.cast_nonneg _) _)) (tri_nonneg _ _)
  have hsupp : ∀ n, F n ≠ 0 → x * exp (-δ) < n ∧ (n : ℝ) < x := by
    intro n hn
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exfalso; apply hn; simp [hF]
      · exact h
    have htri : tri (δ / 2) (log n - (log x - δ / 2)) ≠ 0 := by
      intro h0; apply hn; simp only [hF, h0, mul_zero]
    exact tri_ne_zero_window hδ hx0 hn0 htri
  have hvm : ∀ n, F n ≠ 0 → ArithmeticFunction.vonMangoldt n ≠ 0 := by
    intro n hn h0; apply hn; simp only [hF, h0, zero_mul]
  have h1 : ∑' n, F n = ∑ n ∈ range (N + 1), F n := by
    apply tsum_eq_sum
    intro n hn
    by_contra hne
    have h3 := (hsupp n hne).2
    rw [mem_range, not_lt] at hn
    have : n ≤ N := Nat.le_floor h3.le
    omega
  set s := (Icc 2 K ×ˢ range (N + 1)).image (fun q : ℕ × ℕ => q.2 ^ q.1) with hs
  have h2 : ∑ n ∈ range (N + 1), F n ≤ ∑ n ∈ s, F n := by
    rw [← sum_filter_ne_zero]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hF0 i)
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨hlo, hhi⟩ := hsupp n hn.2
    obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 (hvm _ hn.2))
    rw [mem_image]
    refine ⟨(k, p), ?_, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hk2
      have : k = 1 := by omega
      subst this
      exact hnp p hp (by simpa using hlo) (by simpa using hhi)
    have hpN : p ^ k ≤ N := Nat.le_floor hhi.le
    rw [mem_product, mem_Icc, mem_range]
    refine ⟨⟨hk2, ?_⟩, ?_⟩
    · exact Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_left hp.two_le k) hpN)
    · have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      omega
  have hpt : ∀ k : ℕ, k ≠ 0 → ∀ m : ℕ,
      x * exp (-δ) < ((m ^ k : ℕ) : ℝ) ∧ ((m ^ k : ℕ) : ℝ) < x →
      F (m ^ k) ≤ log x / k * (exp (δ / 2) / √x) := by
    intro k hk m hm
    obtain ⟨hlo, hhi⟩ := hm
    have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hy0 : 0 < x * exp (-δ) := by positivity
    have hmk : (0 : ℝ) < ((m ^ k : ℕ) : ℝ) := hy0.trans hlo
    have hΛ : (ArithmeticFunction.vonMangoldt (m ^ k) : ℝ) ≤ log x / k := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk]
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      rw [le_div_iff₀ hkr]
      have : log (((m ^ k : ℕ) : ℝ)) < log x := log_lt_log hmk hhi
      rw [Nat.cast_pow, log_pow] at this
      linarith
    have hr : (((m ^ k : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ exp (δ / 2) / √x := by
      have := rpow_le_rpow_of_nonpos hy0 hlo.le (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      refine this.trans (le_of_eq ?_)
      rw [rpow_def_of_pos hy0, log_mul hx0.ne' (exp_pos _).ne', log_exp, sqrt_eq_rpow,
        rpow_def_of_pos hx0, ← exp_sub]
      congr 1
      ring
    have ht := tri_le_one (show 0 < δ / 2 by linarith) (log ((m ^ k : ℕ) : ℝ) - (log x - δ / 2))
    have hB : 0 ≤ log x / k * (exp (δ / 2) / √x) :=
      mul_nonneg (div_nonneg hlx hkr.le) (div_nonneg (exp_pos _).le (sqrt_nonneg _))
    simp only [hF]
    calc _ ≤ (log x / k) * (exp (δ / 2) / √x) * 1 :=
          mul_le_mul (mul_le_mul hΛ hr (rpow_nonneg (Nat.cast_nonneg _) _)
            (div_nonneg hlx hkr.le)) ht (tri_nonneg _ _) hB
      _ = _ := mul_one _
  have h4 : ∀ k ∈ Icc 2 K, ∑ m ∈ range (N + 1), F (m ^ k) ≤
      log x / k * (exp (δ / 2) / √x) * (δ * x ^ ((1 : ℝ) / k) / k + 1) := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (mem_Icc.1 hk).1; omega
    have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hB : 0 ≤ log x / k * (exp (δ / 2) / √x) :=
      mul_nonneg (div_nonneg hlx hkr.le) (div_nonneg (exp_pos _).le (sqrt_nonneg _))
    rw [← sum_filter_of_ne (p := fun m => x * exp (-δ) < ((m ^ k : ℕ) : ℝ) ∧
      ((m ^ k : ℕ) : ℝ) < x) (fun m _ hm => hsupp _ hm)]
    refine (sum_le_card_nsmul _ _ _ (fun m hm => hpt k hk0 m (mem_filter.1 hm).2)).trans ?_
    rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (kpow_count x δ hx0 hδ.le k hk0 _ (fun m hm => (mem_filter.1 hm).2)) hB
  calc ∑' n, F n = ∑ n ∈ range (N + 1), F n := h1
    _ ≤ ∑ n ∈ s, F n := h2
    _ ≤ ∑ q ∈ Icc 2 K ×ˢ range (N + 1), F (q.2 ^ q.1) :=
        sum_image_le_of_nonneg (fun u _ => hF0 u)
    _ = ∑ k ∈ Icc 2 K, ∑ m ∈ range (N + 1), F (m ^ k) := sum_product _ _ _
    _ ≤ ∑ k ∈ Icc 2 K, log x / k * (exp (δ / 2) / √x) * (δ * x ^ ((1 : ℝ) / k) / k + 1) :=
        sum_le_sum h4
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl (fun k _ => ?_)
        ring
end U64
namespace U64
open Real Finset U63F
lemma fejer_le_inv {a : ℝ} (ha : 0 < a) (t : ℝ) : fejer a t ≤ (a + 4 / a) * (1 + t ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 := fejer_le ha t
  have h2 := fejer_mul_sq_le ha t
  nlinarith
lemma summable_fejer {ι : Type} (γ : ι → ℝ) (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹)
    {a : ℝ} (ha : 0 < a) : Summable fun i => fejer a (γ i) :=
  Summable.of_nonneg_of_le (fun _ => fejer_nonneg ha _) (fun _ => fejer_le_inv ha _)
    (hγ.mul_left _)
lemma zero_cos_le {ι : Type} (γ : ι → ℝ) (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹)
    {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∑' i, Real.cos (c * γ i) * fejer a (γ i) ≤ ∑' i, fejer a (γ i) := by
  have hs := summable_fejer γ hγ ha
  have hb : ∀ i, |Real.cos (c * γ i) * fejer a (γ i)| ≤ fejer a (γ i) := fun i => by
    rw [abs_mul, abs_of_nonneg (fejer_nonneg ha _)]
    exact mul_le_of_le_one_left (fejer_nonneg ha _) (abs_cos_le_one _)
  have hs2 : Summable fun i => Real.cos (c * γ i) * fejer a (γ i) :=
    Summable.of_norm_bounded hs (fun i => by rw [Real.norm_eq_abs]; exact hb i)
  exact hs2.tsum_le_tsum (fun i => (le_abs_self _).trans (hb i)) hs
theorem core_large {ι : Type} [Countable ι] (γ : ι → ℝ)
    (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹)
    (hC6 : ∀ t : ℝ, ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n)
      = 1 / (1 + t ^ 2) - ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2)
        + ∑' k : ℕ, U63F.tau k t - (Real.eulerMascheroniConstant + Real.log Real.pi) / 2)
    (x : ℝ) (hx : 1024 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x - 5 / 4 * Real.sqrt x * Real.log x < p ∧ (p : ℝ) < x := by
  obtain ⟨hd0, hd2, -, hdl, hy2⟩ := U63.dl_side x hx
  by_contra hno
  have hx0 : 0 < x := by linarith
  have hnp : ∀ p : ℕ, p.Prime → x * exp (-U63.dl x) < p → (p : ℝ) < x → False := by
    intro p hp h1 h2
    exact hno ⟨p, hp, lt_of_le_of_lt (U63.x_exp_neg_dl_ge x hx0) h1, h2⟩
  have ha0 : 0 < U63.dl x / 2 := by linarith
  have hac : U63.dl x / 2 < log x - U63.dl x / 2 := by linarith
  have hE3 := U63F.E3 γ hγ ha0 hac hC6
  have hE5 := E5 x (U63.dl x) (by linarith) hd0 hnp
  have hM := U63F.E4_main ha0 (log x - U63.dl x / 2)
  have hT := U63F.E4_trivial ha0 hac
  have hZc := zero_cos_le γ hγ ha0 (log x - U63.dl x / 2)
  have hZb := U63F.zero_sum_bound γ hγ ha0 (by linarith) hC6
  have hsq : √x = exp (log x / 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hx0]; congr 1; ring
  have hmain : U63.dl x / 2 * exp ((log x - U63.dl x / 2) / 2)
      = U63.dl x / 2 * √x * exp (-(U63.dl x) / 4) := by
    rw [hsq, mul_assoc, ← exp_add]; congr 2; ring
  have hdne : U63.dl x ≠ 0 := hd0.ne'
  have e1 : exp (U63.dl x / 2 / 2) = exp (U63.dl x / 4) := by congr 1; ring
  have e2 : log (5 / 4 + 1 / (U63.dl x / 2))
      = log (1 / U63.dl x) + log 2 + log (1 + 5 * U63.dl x / 8) := by
    rw [← log_mul (by positivity) (by norm_num), ← log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have hZ : ∑' i, Real.cos ((log x - U63.dl x / 2) * γ i) * fejer (U63.dl x / 2) (γ i)
      ≤ log (1 / U63.dl x) + log 2 - log π + log (1 + 5 * U63.dl x / 8)
        + U63.dl x / 2 * exp (U63.dl x / 4) := by
    rw [e1, e2] at hZb
    linarith
  have hy0 : 0 < x * exp (-U63.dl x) := by positivity
  have hly : log (x * exp (-U63.dl x)) = log x - U63.dl x := by
    rw [log_mul hx0.ne' (exp_pos _).ne', log_exp]; ring
  have h4 : 4 ≤ exp (2 * (log x - U63.dl x)) := by
    have h2l : log 2 ≤ log x - U63.dl x := by rw [← hly]; exact log_le_log (by norm_num) hy2
    have : exp (2 * log 2) = 4 := by
      rw [show 2 * log 2 = log 2 + log 2 by ring, exp_add, exp_log two_pos]; norm_num
    rw [← this]; exact exp_le_exp.2 (by linarith)
  have hr : exp (-2 * (log x - U63.dl x / 2 - U63.dl x / 2)) ≤ 1 / 4 := by
    rw [show -2 * (log x - U63.dl x / 2 - U63.dl x / 2) = -(2 * (log x - U63.dl x)) by ring,
      exp_neg]
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    exact h4
  have hTb : U63.dl x / 2 * exp (-(5 / 2) * (log x - U63.dl x / 2 - U63.dl x / 2)) /
        (1 - exp (-2 * (log x - U63.dl x / 2 - U63.dl x / 2)))
      ≤ U63.dl x * (x * exp (-U63.dl x)) ^ (-5 / 2 : ℝ) := by
    have hE : (x * exp (-U63.dl x)) ^ (-5 / 2 : ℝ)
        = exp (-(5 / 2) * (log x - U63.dl x / 2 - U63.dl x / 2)) := by
      rw [rpow_def_of_pos hy0, hly]; congr 1; ring
    rw [hE, div_le_iff₀ (by linarith)]
    have hpos : 0 ≤ U63.dl x * exp (-(5 / 2) * (log x - U63.dl x / 2 - U63.dl x / 2)) :=
      mul_nonneg hd0.le (exp_pos _).le
    nlinarith
  have key := U63.E6_margin_PP x hx (Nat.log 2 ⌊x⌋₊) (two_pow_log_le x (by linarith))
    _ _ hZ (hT.trans hTb)
  rw [← hmain] at key
  linarith
theorem core (ι : Type) [Countable ι] (γ : ι → ℝ) (hγ : Summable fun i => (1 + γ i ^ 2)⁻¹)
    (hC6 : ∀ t : ℝ, ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n)
      = 1 / (1 + t ^ 2) - ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - γ i) ^ 2)
        + ∑' k : ℕ, U63F.tau k t - (Real.eulerMascheroniConstant + Real.log Real.pi) / 2) :
    ∀ x : ℝ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧
      x - 4 / Real.pi * Real.sqrt x * Real.log x < p ∧ (p : ℝ) ≤ x :=
  U63.G1 (fun x hx => core_large γ hγ hC6 x hx)
end U64
namespace U64RH
open Complex
noncomputable def xi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring
lemma completed_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  intro h
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; linarith
  have hz := riemannZeta_def_of_ne_zero hs0
  rw [h, zero_div] at hz
  exact riemannZeta_ne_zero_of_one_le_re hs hz
lemma re_half_of_xi_zero (hRH : RiemannHypothesis) {s : ℂ} (h : xi s = 0) : s.re = 1 / 2 := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at h; unfold xi at h; norm_num at h
  have hs1 : s ≠ 1 := by intro h1; rw [h1] at h; unfold xi at h; norm_num at h
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hL : completedRiemannZeta s = 0 := by
    have hxi : s * (s - 1) * completedRiemannZeta s = 2 * xi s := by
      unfold xi; rw [completedRiemannZeta_eq]
      have : (s - 1) = -(1 - s) := by ring
      field_simp
      ring
    rw [h, mul_zero] at hxi
    have hm : s * (s - 1) ≠ 0 := mul_ne_zero hs0 (sub_ne_zero.mpr hs1)
    rcases mul_eq_zero.mp hxi with h' | h'
    · exact absurd h' hm
    · exact h'
  have hlt : s.re < 1 := by
    by_contra hc; push Not at hc; exact completed_ne_zero_of_one_le_re hc hL
  have hgt : 0 < s.re := by
    by_contra hc; push Not at hc
    apply completed_ne_zero_of_one_le_re (s := 1 - s)
    · simp; linarith
    · rw [completedRiemannZeta_one_sub]; exact hL
  have hz : riemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, hL, zero_div]
  apply hRH s hz _ hs1
  rintro ⟨n, hn⟩
  have : s.re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith
lemma normSq_of_re_half {z : ℂ} (hz : z.re = 1 / 2) : normSq z = 1 / 4 + z.im ^ 2 := by
  rw [normSq_apply, hz]; ring
lemma ne_zero_of_re_half {z : ℂ} (hz : z.re = 1 / 2) : z ≠ 0 := by
  intro h; rw [h] at hz; norm_num at hz
lemma term_bound {z : ℂ} (hz : z.re = 1 / 2) {t : ℝ} (ht : 1 / 4 ≤ (t - 1 / 2) ^ 2) :
    ‖1 / ((t : ℂ) - z) + 1 / z‖ ≤ |t| * ‖z‖⁻¹ ^ 2 := by
  have hz0 := ne_zero_of_re_half hz
  have hn : normSq z ≤ normSq ((t : ℂ) - z) := by
    rw [normSq_of_re_half hz, normSq_apply]; simp [hz]; nlinarith
  have hpos : 0 < normSq z := normSq_pos.mpr hz0
  have htz : (t : ℂ) - z ≠ 0 := by
    intro h; rw [h, map_zero] at hn; linarith
  have heq : 1 / ((t : ℂ) - z) + 1 / z = (t : ℂ) / (z * ((t : ℂ) - z)) := by
    field_simp; ring
  rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖z‖ ≤ ‖(t : ℂ) - z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_sq (norm_nonneg ((t : ℂ) - z)),
      Complex.sq_norm, Complex.sq_norm]
    exact Real.sqrt_le_sqrt hn
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [inv_pow, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  rw [sq]; exact mul_le_mul_of_nonneg_left h1 h2.le
section
variable {ι : Type} [Countable ι] (ρ : ι → ℂ) (B : ℂ)
omit [Countable ι] in
theorem hre (hzero : ∀ i, (ρ i * (ρ i - 1) * completedRiemannZeta₀ (ρ i) + 1) / 2 = 0)
    (hRH : RiemannHypothesis) : ∀ i, (ρ i).re = 1 / 2 :=
  fun i => re_half_of_xi_zero hRH (hzero i)
omit [Countable ι] in
theorem hsumre (hzero : ∀ i, (ρ i * (ρ i - 1) * completedRiemannZeta₀ (ρ i) + 1) / 2 = 0)
    (hsum : Summable (fun i => ‖ρ i‖⁻¹ ^ 2)) (hRH : RiemannHypothesis) :
    Summable fun i => (1 + (ρ i).im ^ 2)⁻¹ := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hsum
  have h := hre ρ hzero hRH i
  rw [inv_pow, Complex.sq_norm, normSq_of_re_half h]
  apply inv_anti₀ (by positivity); linarith
omit [Countable ι] in
theorem hB (hzero : ∀ i, (ρ i * (ρ i - 1) * completedRiemannZeta₀ (ρ i) + 1) / 2 = 0)
    (hall : ∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 = 0 → ∃ i, ρ i = s)
    (hsum : Summable (fun i => ‖ρ i‖⁻¹ ^ 2))
    (hlog : ∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0 →
      logDeriv (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) s =
        B + ∑' i, (1 / (s - ρ i) + 1 / ρ i))
    (hRH : RiemannHypothesis) : B.re = -∑' i, (1 / ρ i).re := by
  have hr := hre ρ hzero hRH
  have hne : ∀ s : ℂ, s.re ≠ 1 / 2 → xi s ≠ 0 := by
    intro s hs h0
    obtain ⟨i, hi⟩ := hall s h0
    exact hs (hi ▸ hr i)
  have hx2 : xi 2 ≠ 0 := hne 2 (by norm_num)
  have hxm : xi (-1) ≠ 0 := hne (-1) (by norm_num)
  have hd : Differentiable ℂ xi :=
    (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
        differentiable_completedZeta₀).add_const 1).div_const 2
  have hfe : logDeriv xi (-1) = -logDeriv xi 2 := by
    have hder : deriv xi (-1) = -deriv xi 2 := by
      have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) (-1) := by
        simpa using (hasDerivAt_id (-1 : ℂ)).const_sub 1
      have h2 : HasDerivAt xi (deriv xi (1 - (-1))) (1 - (-1)) := (hd _).hasDerivAt
      have h3 := h2.comp (-1 : ℂ) h1
      have h4 : (xi ∘ HSub.hSub 1) = xi := funext fun w => xi_one_sub w
      rw [h4] at h3
      rw [h3.deriv]; norm_num
    rw [logDeriv_apply, logDeriv_apply, hder]
    have : xi (-1) = xi 2 := by rw [← xi_one_sub]; norm_num
    rw [this, neg_div]
  have e2 := hlog 2 hx2
  have em := hlog (-1) hxm
  change logDeriv xi 2 = _ at e2
  change logDeriv xi (-1) = _ at em
  have hs2 : Summable fun i => 1 / ((2 : ℂ) - ρ i) + 1 / ρ i := by
    refine Summable.of_norm_bounded (hsum.mul_left |(2 : ℝ)|) (fun i => ?_)
    have := term_bound (hr i) (t := 2) (by norm_num)
    simpa using this
  have hsm : Summable fun i => 1 / ((-1 : ℂ) - ρ i) + 1 / ρ i := by
    refine Summable.of_norm_bounded (hsum.mul_left |(-1 : ℝ)|) (fun i => ?_)
    have := term_bound (hr i) (t := -1) (by norm_num)
    simpa using this
  have hsumeq : 0 = 2 * B + ∑' i, ((1 / ((2 : ℂ) - ρ i) + 1 / ρ i) +
      (1 / ((-1 : ℂ) - ρ i) + 1 / ρ i)) := by
    rw [hs2.tsum_add hsm]
    have : logDeriv xi (-1) + logDeriv xi 2 = 0 := by rw [hfe]; ring
    rw [← this, e2, em]; ring
  have hre_eq := congrArg Complex.re hsumeq
  rw [Complex.add_re, re_tsum (hs2.add hsm)] at hre_eq
  have hterm : ∀ i, ((1 / ((2 : ℂ) - ρ i) + 1 / ρ i) +
      (1 / ((-1 : ℂ) - ρ i) + 1 / ρ i)).re = 2 * (1 / ρ i).re := by
    intro i
    have hri := hr i
    set γ := (ρ i).im
    have hρ : ρ i = ⟨1 / 2, γ⟩ := Complex.ext hri rfl
    rw [hρ]
    simp only [Complex.add_re, one_div, Complex.inv_re, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im]
    norm_num
    ring
  simp only [hterm] at hre_eq
  rw [tsum_mul_left, Complex.zero_re, show (2 * B).re = 2 * B.re by simp] at hre_eq
  linarith
end
end U64RH
section C6sec
open Complex Real
namespace U64C6
noncomputable def tau (k : ℕ) (t : ℝ) : ℝ :=
  1 / (2 * ((k : ℝ) + 1)) - (2 * (k : ℝ) + 4) / ((2 * (k : ℝ) + 4) ^ 2 + t ^ 2)
lemma re_one_div (w : ℂ) : (1 / w).re = w.re / (w.re ^ 2 + w.im ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]; ring
lemma F_eq {w : ℂ} (hw : 1 < w.re) :
    (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2
      = w * (w - 1) / 2 * (Gammaℝ w * riemannZeta w) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; norm_num at hw
  have hw1 : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := by linear_combination -h
    rw [this] at hw; norm_num at hw
  have hG : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [riemannZeta_def_of_ne_zero hw0, completedRiemannZeta_eq]
  field_simp
  ring
lemma logDeriv_F {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) s
      = 1 / s + 1 / (s - 1) - (Real.log π : ℂ) / 2 + digamma (s / 2) / 2
        + deriv riemannZeta s / riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have hs1' : s ≠ 1 := by
    intro h; rw [h] at hs; norm_num at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1'
  have hre2 : 0 < (s / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre2
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hP : (π : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hZ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hev : (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) =ᶠ[nhds s]
      (fun w => w * (w - 1) / 2 * ((π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) * riemannZeta w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
    rw [F_eq hw, Gammaℝ_def]; ring
  have hm : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have d1 : HasDerivAt (fun w : ℂ => w * (w - 1) / 2) ((2 * s - 1) / 2) s :=
    (((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)).div_const 2).congr_deriv
      (by ring)
  have d2 : HasDerivAt (fun w : ℂ => (π : ℂ) ^ (-w / 2))
      ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s :=
    (((hasDerivAt_id' s).neg.div_const 2).const_cpow (Or.inl hpi)).congr_deriv
      (by simp only [Pi.neg_apply])
  have d3 : HasDerivAt (fun w : ℂ => Complex.Gamma (w / 2)) (deriv Complex.Gamma (s / 2) * (1 / 2)) s :=
    (differentiableAt_Gamma (s / 2) hm).hasDerivAt.comp s ((hasDerivAt_id' s).div_const 2)
  have d4 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs1').hasDerivAt
  have dg : HasDerivAt
      (fun w => w * (w - 1) / 2 * ((π : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) * riemannZeta w)
      _ s := (d1.mul (d2.mul d3)).mul d4
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds, dg.deriv, Complex.digamma_def,
    logDeriv_apply, ← Complex.ofReal_log Real.pi_pos.le]
  simp only [Pi.mul_apply]
  field_simp
  ring
lemma inv_unit (c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) :
    ((c : ℂ) + (d : ℂ) * I)⁻¹ = (c : ℂ) - (d : ℂ) * I := by
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext
  · simp
    nlinarith [h]
  · simp
    ring
lemma term_re (t : ℝ) (n : ℕ) :
    (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (2 + t * I) n).re
      = (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 * Real.cos (t * Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    set θ : ℝ := t * Real.log n with hθ
    have hpow : (n : ℂ) ^ ((2 : ℂ) + t * I)
        = (((n : ℝ) ^ 2 : ℝ) : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
      rw [Complex.cpow_add _ _ hn0, Complex.cpow_ofNat, Complex.cpow_def_of_ne_zero hn0,
        ← Complex.natCast_log]
      have : (Real.log n : ℂ) * (t * I) = ((θ : ℝ) : ℂ) * I := by
        rw [hθ]; push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hinv := inv_unit _ _ (Real.cos_sq_add_sin_sq θ)
    have hn2 : ((n : ℝ) ^ 2) ≠ 0 := by positivity
    rw [LSeries.term, if_neg hn.ne', hpow, div_mul_eq_div_div, div_eq_mul_inv _ ((_ : ℂ) + _),
      hinv, ← Complex.ofReal_div, Complex.re_ofReal_mul]
    simp [Complex.cos_ofReal_re]
lemma lhs_eq (t : ℝ) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 * Real.cos (t * Real.log n)
      = (-deriv riemannZeta (2 + t * I) / riemannZeta (2 + t * I)).re := by
  have hs : 1 < (2 + t * I : ℂ).re := by simp
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries,
    Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)]
  exact tsum_congr fun n => (term_re t n).symm
lemma hasSum_tele :
    HasSum (fun k : ℕ => 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 1 + 1))) (1 / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have e : ∀ n : ℕ, ∑ i ∈ Finset.range n,
        (1 / (2 * ((i : ℝ) + 1)) - 1 / (2 * ((i : ℝ) + 1 + 1)))
          = 1 / 2 - 1 / 2 * (1 / ((n : ℝ) + 1)) := by
      intro n
      have := Finset.sum_range_sub' (fun i : ℕ => 1 / (2 * ((i : ℝ) + 1))) n
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
      rw [this]
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp
      ring
    simp_rw [e]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub this
  · intro i
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [sub_nonneg]
    apply one_div_le_one_div_of_le
    · positivity
    · linarith
lemma tau_hasSum
    (hdig : ∀ z : ℂ, (∀ n : ℕ, z ≠ -n) → HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (Complex.digamma z + Real.eulerMascheroniConstant))
    (t : ℝ) (s : ℂ) (hsre : s.re = 2) (hsim : s.im = t) :
    HasSum (fun k => tau k t)
      ((digamma (s / 2)).re / 2 + Real.eulerMascheroniConstant / 2 + 2 / (4 + t ^ 2)) := by
  have hzre : (s / 2).re = 1 := by rw [Complex.div_ofNat_re, hsre]; norm_num
  have hzim : (s / 2).im = t / 2 := by rw [Complex.div_ofNat_im, hsim]
  have hm : ∀ n : ℕ, s / 2 ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    rw [hzre, Complex.neg_re, Complex.natCast_re] at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h1 := Complex.hasSum_re (hdig (s / 2) hm)
  have hr : ∀ n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + s / 2)).re
      = ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + 0 ^ 2)
        - ((n : ℝ) + 1) / (((n : ℝ) + 1) ^ 2 + (t / 2) ^ 2) := by
    intro n
    rw [Complex.sub_re, re_one_div, re_one_div]
    simp [hzre, hzim]
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  have h3 := (h2.div_const 2).add hasSum_tele
  have hval : (digamma (s / 2)).re / 2 + Real.eulerMascheroniConstant / 2 + 2 / (4 + t ^ 2)
      = (((digamma (s / 2) + Real.eulerMascheroniConstant).re
          - ∑ i ∈ Finset.range 1, (1 / ((i : ℂ) + 1) - 1 / ((i : ℂ) + s / 2)).re) / 2 + 1 / 2) := by
    rw [Finset.sum_range_one, hr]
    simp only [Complex.add_re, Complex.ofReal_re, Nat.cast_zero]
    have ht : (0 : ℝ) < 4 + t ^ 2 := by positivity
    field_simp
    ring
  rw [hval]
  refine h3.congr_fun fun k => ?_
  · rw [hr]
    unfold tau
    push_cast
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    field_simp
    ring
lemma zero_sum (ι : Type) [Countable ι] (ρ : ι → ℂ) (B : ℂ)
    (hsum : Summable (fun i => ‖ρ i‖⁻¹ ^ 2))
    (hre : ∀ i, (ρ i).re = 1 / 2)
    (hB : B.re = -∑' i, (1 / ρ i).re)
    (t : ℝ) (s : ℂ) (hsre : s.re = 2) (hsim : s.im = t) :
    (B + ∑' i, (1 / (s - ρ i) + 1 / ρ i)).re
      = ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - (ρ i).im) ^ 2) := by
  have hρ0 : ∀ i, ρ i ≠ 0 := fun i h => by
    have := hre i; rw [h] at this; norm_num at this
  have hsρ : ∀ i, (s - ρ i).re = 3 / 2 := fun i => by
    rw [Complex.sub_re, hsre, hre i]; norm_num
  have hsρ0 : ∀ i, s - ρ i ≠ 0 := fun i h => by
    have := hsρ i; rw [h] at this; norm_num at this
  have hnρ : ∀ i, 1 / 2 ≤ ‖ρ i‖ := fun i => by
    have := Complex.abs_re_le_norm (ρ i)
    rwa [hre i, abs_of_pos (by norm_num)] at this
  have hnsρ : ∀ i, 3 / 2 ≤ ‖s - ρ i‖ := fun i => by
    have := Complex.abs_re_le_norm (s - ρ i)
    rwa [hsρ i, abs_of_pos (by norm_num)] at this
  set K : ℝ := 1 + 2 / 3 * ‖s‖ with hK
  have hle : ∀ i, ‖ρ i‖ ≤ K * ‖s - ρ i‖ := fun i => by
    have h1 : ‖ρ i‖ ≤ ‖s‖ + ‖s - ρ i‖ := by
      have := norm_sub_le s (s - ρ i)
      rwa [sub_sub_cancel] at this
    have h2 := hnsρ i
    have h3 := norm_nonneg s
    rw [hK]; nlinarith
  have hbound : ∀ i, ‖1 / (s - ρ i) + 1 / ρ i‖ ≤ ‖s‖ * K * ‖ρ i‖⁻¹ ^ 2 := fun i => by
    have e : 1 / (s - ρ i) + 1 / ρ i = s / ((s - ρ i) * ρ i) := by
      field_simp [hsρ0 i, hρ0 i]; ring
    have ha := hnsρ i
    have hb := hnρ i
    rw [e, norm_div, norm_mul, inv_pow, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (hle i) (mul_nonneg (norm_nonneg s) (norm_nonneg (ρ i)))
    nlinarith
  have hS : Summable (fun i => 1 / (s - ρ i) + 1 / ρ i) :=
    Summable.of_norm_bounded (hsum.mul_left (‖s‖ * K)) hbound
  have hv : ∀ i, (1 / ρ i).re = 1 / 2 * ‖ρ i‖⁻¹ ^ 2 := fun i => by
    rw [re_one_div, inv_pow, Complex.sq_norm, Complex.normSq_apply, hre i]; ring
  have hvS : Summable fun i => (1 / ρ i).re :=
    (hsum.mul_left (1 / 2)).congr (fun i => (hv i).symm)
  have huS : Summable fun i => (1 / (s - ρ i)).re :=
    ((Complex.hasSum_re hS.hasSum).summable.sub hvS).congr (fun i => by simp [Complex.add_re])
  have hsplit : ∑' i, (1 / (s - ρ i) + 1 / ρ i).re
      = ∑' i, (1 / (s - ρ i)).re + ∑' i, (1 / ρ i).re := by
    simp only [Complex.add_re]
    exact (huS.hasSum.add hvS.hasSum).tsum_eq
  rw [Complex.add_re, Complex.re_tsum hS, hB, hsplit, show ∀ a b : ℝ, -b + (a + b) = a from fun a b => by ring]
  refine tsum_congr fun i => ?_
  have him : (s - ρ i).im = t - (ρ i).im := by rw [Complex.sub_im, hsim]
  rw [re_one_div, hsρ i, him]
theorem C6 (ι : Type) [Countable ι] (ρ : ι → ℂ) (B : ℂ)
    (hsum : Summable (fun i => ‖ρ i‖⁻¹ ^ 2))
    (hlog : ∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0 →
      logDeriv (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) s
        = B + ∑' i, (1 / (s - ρ i) + 1 / ρ i))
    (hdig : ∀ z : ℂ, (∀ n : ℕ, z ≠ -n) → HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (Complex.digamma z + Real.eulerMascheroniConstant))
    (hre : ∀ i, (ρ i).re = 1 / 2)
    (hB : B.re = -∑' i, (1 / ρ i).re) :
    ∀ t : ℝ, ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n)
      = 1 / (1 + t ^ 2) - ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - (ρ i).im) ^ 2)
        + ∑' k : ℕ, tau k t - (Real.eulerMascheroniConstant + Real.log π) / 2 := by
  intro t
  rw [lhs_eq t]
  set s : ℂ := 2 + t * I with hs
  have hsre : s.re = 2 := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have h1 : 1 < s.re := by rw [hsre]; norm_num
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hsre; norm_num at hsre
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.sub_re, hsre] at this; norm_num at this
  have hFs : (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0 := by
    rw [F_eq h1]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hs0 hs1) two_ne_zero)
      (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by linarith))
        (riemannZeta_ne_zero_of_one_lt_re h1))
  have hL := logDeriv_F h1
  rw [hlog s hFs] at hL
  have hZ := zero_sum ι ρ B hsum hre hB t s hsre hsim
  have hT := (tau_hasSum hdig t s hsre hsim).tsum_eq
  have h1s : (1 / s).re = 2 / (4 + t ^ 2) := by
    rw [re_one_div, hsre, hsim]; ring
  have h1s1 : (1 / (s - 1)).re = 1 / (1 + t ^ 2) := by
    rw [re_one_div, Complex.sub_re, Complex.sub_im, hsre, hsim]; norm_num
  have e : -deriv riemannZeta s / riemannZeta s
      = 1 / s + 1 / (s - 1) - (Real.log π : ℂ) / 2 + digamma (s / 2) / 2
        - (B + ∑' i, (1 / (s - ρ i) + 1 / ρ i)) := by
    rw [hL]; ring
  rw [e, Complex.sub_re, hZ]
  simp only [Complex.add_re, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re]
  rw [h1s, h1s1, hT]
  ring
theorem C6_full (ι : Type) [Countable ι] (ρ : ι → ℂ) (B : ℂ)
    (hzero : ∀ i, (ρ i * (ρ i - 1) * completedRiemannZeta₀ (ρ i) + 1) / 2 = 0)
    (hall : ∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 = 0 → ∃ i, ρ i = s)
    (hsum : Summable (fun i => ‖ρ i‖⁻¹ ^ 2))
    (hlog : ∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0 →
      logDeriv (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) s
        = B + ∑' i, (1 / (s - ρ i) + 1 / ρ i))
    (hdig : ∀ z : ℂ, (∀ n : ℕ, z ≠ -n) → HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (Complex.digamma z + Real.eulerMascheroniConstant))
    (hre : ∀ i, (ρ i).re = 1 / 2)
    (hB : B.re = -∑' i, (1 / ρ i).re)
    (hsumre : Summable fun i => (1 + (ρ i).im ^ 2)⁻¹) :
    ∀ t : ℝ, ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ 2 *
        Real.cos (t * Real.log n)
      = 1 / (1 + t ^ 2) - ∑' i, (3 / 2) / ((3 / 2) ^ 2 + (t - (ρ i).im) ^ 2)
        + ∑' k : ℕ, tau k t - (Real.eulerMascheroniConstant + Real.log π) / 2 :=
  C6 ι ρ B hsum hlog hdig hre hB
end U64C6
end C6sec
namespace U65
theorem H4_proof : ∀ (ι : Type) (ρ : ι → ℂ) (B : ℂ), Countable ι →
    (∀ i, (ρ i * (ρ i - 1) * completedRiemannZeta₀ (ρ i) + 1) / 2 = 0) →
    (∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 = 0 → ∃ i, ρ i = s) →
    Summable (fun i => ‖ρ i‖⁻¹ ^ 2) →
    (∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0 →
      logDeriv (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) s =
        B + ∑' i, (1 / (s - ρ i) + 1 / ρ i)) →
    (∀ z : ℂ, (∀ n : ℕ, z ≠ -n) →
      HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        (Complex.digamma z + Real.eulerMascheroniConstant)) →
    RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x - 4 / Real.pi * Real.sqrt x * Real.log x < p ∧ (p : ℝ) ≤ x := by
  intro ι ρ B hc hz hall hs hl hdig hRH
  haveI := hc
  have hre := U64RH.hre ρ hz hRH
  have hB := U64RH.hB ρ B hz hall hs hl hRH
  have hγ := U64RH.hsumre ρ hz hs hRH
  have h6 := U64C6.C6 ι ρ B hs hl hdig hre hB
  exact U64.core ι (fun i => (ρ i).im) hγ (fun t => by
    rw [h6 t]; rfl)
end U65
theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R3_H2_R1_H2_R1.H4 :=
  U65.H4_proof
