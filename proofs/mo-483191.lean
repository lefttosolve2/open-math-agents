import OMAStatements.S_mo_483191

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.P_mo_483191

open OMA.S_mo_483191

private lemma fourier_real_eq (f : ℝ → ℝ) (t : ℝ) :
    𝓕 (fun y : ℝ => (f y : ℂ)) t =
      ∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * (y * t)) * Complex.I) * (f y : ℂ) := by
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (fun y => (f y : ℂ)) t = _
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hmul : (innerₗ ℝ y t : ℝ) = y * t := by
    change t * y = y * t
    ring
  rw [hmul, smul_eq_mul]

private lemma fourier_im_zero_and_even {f : ℝ → ℝ} (heven : Function.Even f)
    (hf_int : Integrable f) :
    (∀ t : ℝ, (𝓕 (fun y : ℝ => (f y : ℂ)) t).im = 0) ∧
    (∀ t : ℝ, (𝓕 (fun y : ℝ => (f y : ℂ)) t).re =
      ∫ y : ℝ, f y * Real.cos (2 * Real.pi * y * t)) ∧
    Function.Even (fun t : ℝ => (𝓕 (fun y : ℝ => (f y : ℂ)) t).re) := by
  have hint_prod : ∀ t : ℝ, Integrable
      (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * (y * t)) * Complex.I) * (f y : ℂ)) := by
    intro t
    have hmeas : AEStronglyMeasurable
        (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * (y * t)) * Complex.I) * (f y : ℂ)) volume := by
      have h1 : Continuous (fun y : ℝ => Complex.exp (↑(-2 * Real.pi * (y * t)) * Complex.I)) := by
        fun_prop
      exact h1.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
    refine hf_int.norm.mono' hmeas (ae_of_all _ fun y => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have him : ∀ t : ℝ, (𝓕 (fun y : ℝ => (f y : ℂ)) t).im = 0 := by
    intro t
    rw [fourier_real_eq]
    have hcomm := (Complex.imCLM.integral_comp_comm (hint_prod t)).symm
    change Complex.imCLM (∫ y : ℝ, _) = 0
    rw [hcomm]
    have hfun : (fun y : ℝ => Complex.imCLM
        (Complex.exp (↑(-2 * Real.pi * (y * t)) * Complex.I) * (f y : ℂ))) =
        fun y => -(f y * Real.sin (2 * Real.pi * y * t)) := by
      ext y
      simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, add_zero, Complex.exp_ofReal_mul_I_im]
      have : -2 * Real.pi * (y * t) = -(2 * Real.pi * y * t) := by ring
      rw [this, Real.sin_neg]
      ring
    rw [hfun]
    have hodd : ∀ y : ℝ, -(f (-y) * Real.sin (2 * Real.pi * (-y) * t)) =
        -(-(f y * Real.sin (2 * Real.pi * y * t))) := by
      intro y
      rw [heven y]
      have : 2 * Real.pi * (-y) * t = -(2 * Real.pi * y * t) := by ring
      rw [this, Real.sin_neg]
      ring
    have hneg := integral_neg_eq_self (fun y : ℝ => -(f y * Real.sin (2 * Real.pi * y * t))) volume
    simp_rw [hodd, integral_neg] at hneg
    rw [integral_neg]
    linarith
  have hre : ∀ t : ℝ, (𝓕 (fun y : ℝ => (f y : ℂ)) t).re =
      ∫ y : ℝ, f y * Real.cos (2 * Real.pi * y * t) := by
    intro t
    rw [fourier_real_eq]
    have hcomm := (Complex.reCLM.integral_comp_comm (hint_prod t)).symm
    change Complex.reCLM (∫ y : ℝ, _) = _
    rw [hcomm]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
    have : -2 * Real.pi * (y * t) = -(2 * Real.pi * y * t) := by ring
    rw [this, Real.cos_neg, mul_comm]
  have hev : Function.Even (fun t : ℝ => (𝓕 (fun y : ℝ => (f y : ℂ)) t).re) := by
    intro t
    dsimp only
    rw [hre (-t), hre t]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have : 2 * Real.pi * y * (-t) = -(2 * Real.pi * y * t) := by ring
    rw [this, Real.cos_neg]
  exact ⟨him, hre, hev⟩

private lemma integral_cos_eq_sineKernel (x y : ℝ) (hx : 0 ≤ x) :
    (∫ t in Ioc (0 : ℝ) x, Real.cos (2 * Real.pi * y * t)) = sineKernel x y := by
  rw [← intervalIntegral.integral_of_le hx]
  unfold sineKernel
  split_ifs with hy
  · subst hy
    simp
  · have hc : 2 * Real.pi * y ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy
    have hd : ∀ t : ℝ, HasDerivAt
        (fun s => Real.sin (2 * Real.pi * y * s) / (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * y * t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * y * s) (2 * Real.pi * y) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * y)
      have h2 := (Real.hasDerivAt_sin (2 * Real.pi * y * t)).comp t h1
      have h3 := h2.div_const (2 * Real.pi * y)
      have heq : Real.cos (2 * Real.pi * y * t) =
          Real.cos (2 * Real.pi * y * t) * (2 * Real.pi * y) / (2 * Real.pi * y) := by
        field_simp [hc]
      rw [heq]
      exact h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x)]
    simp

theorem solution : ∀ (f : ℝ → ℝ), Function.Even f → Continuous f →
    Integrable f → Integrable (𝓕 (fun y => (f y : ℂ))) →
    (∀ t : ℝ, (𝓕 (fun y => (f y : ℂ)) t).im = 0) ∧
    ((∀ x : ℝ, 0 ≤ ∫ t in Iic x, (𝓕 (fun y => (f y : ℂ)) t).re) ↔
    (∀ x : ℝ, 0 ≤ x → |∫ y, f y * sineKernel x y| ≤ f 0 / 2)) := by
  intro f heven hf_cont hf_int hF_int
  obtain ⟨hF_im, hF_re, hF_even⟩ := fourier_im_zero_and_even heven hf_int
  refine ⟨hF_im, ?_⟩
  let g : ℝ → ℝ := fun t => (𝓕 (fun y : ℝ => (f y : ℂ)) t).re
  have hg_int : Integrable g := Complex.reCLM.integrable_comp hF_int
  -- Total integral of `g` is `f 0` by Fourier inversion.
  have hg_tot : ∫ t : ℝ, g t = f 0 := by
    have hfC_cont : Continuous (fun y : ℝ => (f y : ℂ)) := Complex.continuous_ofReal.comp hf_cont
    have hfC_int : Integrable (fun y : ℝ => (f y : ℂ)) := Complex.ofRealCLM.integrable_comp hf_int
    have hinv := congrFun (hfC_cont.fourierInv_fourier_eq hfC_int hF_int) 0
    have h0 : 𝓕⁻ (𝓕 (fun y : ℝ => (f y : ℂ))) 0 = ∫ t : ℝ, 𝓕 (fun y : ℝ => (f y : ℂ)) t := by
      change VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ ℝ)
          (𝓕 (fun y : ℝ => (f y : ℂ))) 0 = _
      simp [VectorFourier.fourierIntegral]
    rw [h0] at hinv
    have hre_tot : (∫ t : ℝ, 𝓕 (fun y : ℝ => (f y : ℂ)) t).re = f 0 := by
      rw [hinv]; simp
    have hcomm := Complex.reCLM.integral_comp_comm hF_int
    simpa [g] using hcomm.trans hre_tot
  -- By evenness of `g`, `∫ t in Iic 0, g t = f 0 / 2`.
  have hg_half : ∫ t in Iic (0 : ℝ), g t = f 0 / 2 := by
    have hsplit : (∫ t in Iic (0 : ℝ), g t) + (∫ t in Ioi (0 : ℝ), g t) = ∫ t : ℝ, g t := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_int.integrableOn hg_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hsym : ∫ t in Ioi (0 : ℝ), g t = ∫ t in Iic (0 : ℝ), g t := by
      have h1 : ∫ t in Ioi (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g (-t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => (hF_even t).symm
      have h2 := integral_comp_neg_Ioi (f := g) (c := (0 : ℝ))
      simp only [neg_zero] at h2
      rw [h1, h2, integral_Iic_eq_integral_Iio]
    linarith
  -- For `x ≥ 0`, `∫ t in Ioc 0 x, g t = ∫ y, f y * sineKernel x y` via Fubini.
  have hIoc_eq : ∀ x : ℝ, 0 ≤ x → ∫ t in Ioc (0 : ℝ) x, g t = ∫ y : ℝ, f y * sineKernel x y := by
    intro x hx
    have hprod_int : Integrable (Function.uncurry fun t y : ℝ => f y * Real.cos (2 * Real.pi * y * t))
        ((volume.restrict (Ioc (0 : ℝ) x)).prod volume) := by
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun t y : ℝ => f y * Real.cos (2 * Real.pi * y * t))
          ((volume.restrict (Ioc (0 : ℝ) x)).prod volume) := by
        have hcont : Continuous (fun p : ℝ × ℝ => f p.2 * Real.cos (2 * Real.pi * p.2 * p.1)) := by
          exact (hf_cont.comp continuous_snd).mul
            (Real.continuous_cos.comp ((continuous_const.mul continuous_snd).mul continuous_fst))
        exact hcont.aestronglyMeasurable
      have hdom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖f p.2‖)
          ((volume.restrict (Ioc (0 : ℝ) x)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) x)) :=
          integrableOn_const (by simp [Real.volume_Ioc])
        exact h1.mul_prod hf_int.norm
      refine hdom.mono' hmeas (ae_of_all _ fun ⟨t, y⟩ => ?_)
      simp only [Function.uncurry_apply_pair, one_mul, norm_mul, Real.norm_eq_abs]
      calc |f y| * |Real.cos (2 * Real.pi * y * t)|
          ≤ |f y| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |f y| := mul_one _
    calc ∫ t in Ioc (0 : ℝ) x, g t
        = ∫ t in Ioc (0 : ℝ) x, ∫ y : ℝ, f y * Real.cos (2 * Real.pi * y * t) :=
          setIntegral_congr_fun measurableSet_Ioc fun t _ => hF_re t
      _ = ∫ y : ℝ, ∫ t in Ioc (0 : ℝ) x, f y * Real.cos (2 * Real.pi * y * t) :=
          integral_integral_swap hprod_int
      _ = ∫ y : ℝ, f y * sineKernel x y := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          rw [integral_const_mul, integral_cos_eq_sineKernel x y hx]
  -- Relate `∫_{Iic x} g` and `∫_{Iic (-x)} g` to `f 0 / 2 ± ∫_{Ioc 0 x} g`.
  have hIic_pos : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic x, g t = f 0 / 2 + ∫ t in Ioc (0 : ℝ) x, g t := by
    intro x hx
    have hunion : Iic (0 : ℝ) ∪ Ioc (0 : ℝ) x = Iic x := Set.Iic_union_Ioc_eq_Iic hx
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1 ht2.1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
      hg_half]
  have hIic_neg : ∀ x : ℝ, 0 ≤ x →
      ∫ t in Iic (-x), g t = f 0 / 2 - ∫ t in Ioc (0 : ℝ) x, g t := by
    intro x hx
    have hunion : Iic (-x) ∪ Ioc (-x) 0 = Iic (0 : ℝ) := Set.Iic_union_Ioc_eq_Iic (by linarith)
    have hdisj : Disjoint (Iic (-x)) (Ioc (-x) 0) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1 ht2.1
    have hadd : (∫ t in Iic (-x), g t) + (∫ t in Ioc (-x) 0, g t) = f 0 / 2 := by
      rw [← setIntegral_union hdisj measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn,
        hunion, hg_half]
    have hsym_Ioc : ∫ t in Ioc (-x) (0 : ℝ), g t = ∫ t in Ioc (0 : ℝ) x, g t := by
      rw [← intervalIntegral.integral_of_le (by linarith : -x ≤ 0),
          ← intervalIntegral.integral_of_le hx]
      have h1 := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := x)
      simp only [neg_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun t _ => hF_even t
    linarith
  constructor
  · intro hall x hx
    have h1 := hall x
    have h2 := hall (-x)
    rw [hIic_pos x hx, hIoc_eq x hx] at h1
    rw [hIic_neg x hx, hIoc_eq x hx] at h2
    rw [abs_le]
    constructor <;> linarith
  · intro hbd x
    by_cases hx : 0 ≤ x
    · rw [hIic_pos x hx, hIoc_eq x hx]
      have := (abs_le.mp (hbd x hx)).1
      linarith
    · push_neg at hx
      have hnx : 0 ≤ -x := by linarith
      have h1 : x = -(-x) := by ring
      rw [h1, hIic_neg (-x) hnx, hIoc_eq (-x) hnx]
      have := (abs_le.mp (hbd (-x) hnx)).2
      linarith

end OMA.P_mo_483191

theorem OMA.solution : type_of% @OMA.S_mo_483191.main :=
  OMA.P_mo_483191.solution
