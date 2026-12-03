import OMAStatements.S_mo_98263
import Mathlib

namespace OMA.P_mo_98263

open MeasureTheory
open scoped FourierTransform

/-- Global Fourier transform bound from a finite `δ`-net on `[-R, R]`:
- For `|y| ≤ R`, pick `s ∈ samples` with `|y - s| ≤ δ` and bound `‖𝓕 f y - 𝓕 f s‖` by
  `2π δ ∫ ‖x • f x‖` using `‖e(-x y) - e(-x s)‖ ≤ 2π |x| |y - s|`.
- For `|y| > R`, use `𝓕 (deriv f) y = (2π i y) • 𝓕 f y` (`Real.fourier_fderiv`) to get
  `2π |y| ‖𝓕 f y‖ = ‖𝓕 (deriv f) y‖ ≤ ∫ ‖deriv f x‖`. -/
theorem solution : ∀ (f : ℝ → ℂ), Integrable f → Differentiable ℝ f →
    Integrable (deriv f) → Integrable (fun x : ℝ => x • f x) →
    ∀ (R δ M : ℝ) (samples : Finset ℝ), 0 < R →
      (∀ y : ℝ, |y| ≤ R → ∃ s ∈ samples, |y - s| ≤ δ) →
      (∀ s ∈ samples, ‖𝓕 f s‖ ≤ M) →
      ∀ y : ℝ, ‖𝓕 f y‖ ≤ max
        (M + (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ)
        ((∫ x : ℝ, ‖deriv f x‖) / (2 * Real.pi * R)) := by
  intro f hf_int hf_diff hf'_int hxf_int R δ M samples hR hnet hM y
  by_cases hy : |y| ≤ R
  · -- Case 1: `|y| ≤ R`, approximate by nearest sample `s ∈ samples`.
    refine le_trans ?_ (le_max_left _ _)
    obtain ⟨s, hs_mem, hys⟩ := hnet y hy
    have hMs : ‖𝓕 f s‖ ≤ M := hM s hs_mem
    have hdiff_bound : ‖𝓕 f y - 𝓕 f s‖ ≤ (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ := by
      have hsub : 𝓕 f y - 𝓕 f s =
          ∫ x : ℝ, (Complex.exp ((2 * Real.pi * -(x * y) : ℝ) * Complex.I) -
            Complex.exp ((2 * Real.pi * -(x * s) : ℝ) * Complex.I)) • f x := by
        have hF : ∀ w : ℝ, 𝓕 f w =
            ∫ x : ℝ, Complex.exp ((2 * Real.pi * -(x * w) : ℝ) * Complex.I) • f x := by
          intro w
          change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f w = _
          rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          have hmul : (innerₗ ℝ x w : ℝ) = x * w := by
            change w * x = x * w
            ring
          rw [hmul]
          congr 3
          ring
        rw [hF y, hF s, ← integral_sub]
        · congr 1; ext x; rw [sub_smul]
        · exact hf_int.norm.mono' (by fun_prop) (by
            filter_upwards with x
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
        · exact hf_int.norm.mono' (by fun_prop) (by
            filter_upwards with x
            rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
      rw [hsub]
      -- Bound `‖exp(2πi a) - exp(2πi b)‖ ≤ 2π |a - b|`.
      have hchar_lip : ∀ a b : ℝ,
          ‖Complex.exp ((2 * Real.pi * a : ℝ) * Complex.I) -
            Complex.exp ((2 * Real.pi * b : ℝ) * Complex.I)‖ ≤ 2 * Real.pi * |a - b| := by
        intro a b
        have hlip := LipschitzWith.dist_le_mul (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
          (K := 1) (by
            refine lipschitzWith_of_nnnorm_deriv_le (by fun_prop) fun t => ?_
            have hd : HasDerivAt (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I))
                (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
              have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) Complex.I t := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
              exact (Complex.hasDerivAt_exp _).comp t h1
            rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_mul,
              Complex.norm_exp_ofReal_mul_I, Complex.norm_I]
            norm_num) (2 * Real.pi * a) (2 * Real.pi * b)
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs] at hlip
        have hfac : |2 * Real.pi * a - 2 * Real.pi * b| = 2 * Real.pi * |a - b| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        linarith
      have hpt : ∀ x : ℝ,
          ‖(Complex.exp ((2 * Real.pi * -(x * y) : ℝ) * Complex.I) -
            Complex.exp ((2 * Real.pi * -(x * s) : ℝ) * Complex.I)) • f x‖ ≤
            (2 * Real.pi * δ) * ‖x • f x‖ := by
        intro x
        rw [norm_smul, norm_smul, Real.norm_eq_abs]
        have h1 := hchar_lip (-(x * y)) (-(x * s))
        have h2 : |-(x * y) - -(x * s)| = |x| * |y - s| := by
          have : -(x * y) - -(x * s) = -(x * (y - s)) := by ring
          rw [this, abs_neg, abs_mul]
        rw [h2] at h1
        have h3 : 2 * Real.pi * (|x| * |y - s|) ≤ 2 * Real.pi * (|x| * δ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hys (abs_nonneg x)
        calc ‖Complex.exp ((2 * Real.pi * -(x * y) : ℝ) * Complex.I) -
              Complex.exp ((2 * Real.pi * -(x * s) : ℝ) * Complex.I)‖ * ‖f x‖
            ≤ (2 * Real.pi * (|x| * δ)) * ‖f x‖ :=
              mul_le_mul_of_nonneg_right (le_trans h1 h3) (norm_nonneg _)
          _ = (2 * Real.pi * δ) * (|x| * ‖f x‖) := by ring
      calc ‖∫ x : ℝ, (Complex.exp ((2 * Real.pi * -(x * y) : ℝ) * Complex.I) -
            Complex.exp ((2 * Real.pi * -(x * s) : ℝ) * Complex.I)) • f x‖
          ≤ ∫ x : ℝ, ‖(Complex.exp ((2 * Real.pi * -(x * y) : ℝ) * Complex.I) -
              Complex.exp ((2 * Real.pi * -(x * s) : ℝ) * Complex.I)) • f x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, (2 * Real.pi * δ) * ‖x • f x‖ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (hxf_int.norm.const_mul _) (ae_of_all _ hpt)
        _ = (2 * Real.pi * δ) * ∫ x : ℝ, ‖x • f x‖ := integral_const_mul _ _
        _ = (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ := by ring
    have htri : ‖𝓕 f y‖ ≤ ‖𝓕 f s‖ + ‖𝓕 f y - 𝓕 f s‖ := by
      have : 𝓕 f y = 𝓕 f s + (𝓕 f y - 𝓕 f s) := by ring
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  · -- Case 2: `|y| > R`, use `Real.fourier_fderiv`.
    push_neg at hy
    refine le_trans ?_ (le_max_right _ _)
    have hfderiv_eq : fderiv ℝ f = fun x => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f x) := by
      ext x v
      have hfd := (hf_diff x).hasDerivAt.hasFDerivAt.fderiv
      rw [hfd]
      simp
    have hfderiv_int : Integrable (fderiv ℝ f) := by
      rw [hfderiv_eq]
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)).integrable_comp hf'_int)
    have hff := Real.fourier_fderiv hf_int hf_diff hfderiv_int
    have happly := congrArg (fun g : ℝ → ℝ →L[ℝ] ℂ => g y 1) hff
    -- Compare `‖𝓕 (fderiv ℝ f) y 1‖` with `2π |y| ‖𝓕 f y‖` and `∫ ‖deriv f x‖`.
    have hlhs : ‖𝓕 (fderiv ℝ f) y 1‖ ≤ ∫ x : ℝ, ‖deriv f x‖ := by
      have h1 : ‖𝓕 (fderiv ℝ f) y 1‖ ≤ ‖𝓕 (fderiv ℝ f) y‖ * ‖(1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [norm_one, mul_one] at h1
      have h2 : ‖𝓕 (fderiv ℝ f) y‖ ≤ ∫ x : ℝ, ‖fderiv ℝ f x‖ :=
        VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
      have h3 : (fun x : ℝ => ‖fderiv ℝ f x‖) = fun x => ‖deriv f x‖ := by
        ext x
        rw [hfderiv_eq]
        simp [ContinuousLinearMap.norm_smulRight_apply]
      rw [h3] at h2
      exact le_trans h1 h2
    have hrhs : ‖VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 f) y 1‖ =
        2 * Real.pi * |y| * ‖𝓕 f y‖ := by
      rw [VectorFourier.fourierSMulRight_apply]
      have hinner : ((innerSL ℝ) y) 1 = y := by simp
      simp only [ContinuousLinearMap.neg_apply, hinner, norm_smul, norm_neg, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        abs_of_pos Real.pi_pos]
      ring
    rw [happly, hrhs] at hlhs
    have hpos : 0 < 2 * Real.pi * R := by positivity
    rw [le_div_iff₀ hpos]
    have hmul : 2 * Real.pi * R * ‖𝓕 f y‖ ≤ 2 * Real.pi * |y| * ‖𝓕 f y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (le_of_lt hy) (by positivity)
    linarith

end OMA.P_mo_98263

theorem OMA.solution : type_of% @OMA.S_mo_98263.main :=
  OMA.P_mo_98263.solution
