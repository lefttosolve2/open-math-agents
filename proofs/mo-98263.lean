import OMAStatements.S_mo_98263

namespace OMA.X_mo_98263

open MeasureTheory Complex
open scoped FourierTransform

theorem four_le (g : ℝ → ℂ) (w : ℝ) : ‖𝓕 g w‖ ≤ ∫ v : ℝ, ‖g v‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

theorem X_main : ∀ (f : ℝ → ℂ), Integrable f → Differentiable ℝ f →
    Integrable (deriv f) → Integrable (fun x : ℝ => x • f x) →
    ∀ (R δ M : ℝ) (samples : Finset ℝ), 0 < R →
      (∀ y : ℝ, |y| ≤ R → ∃ s ∈ samples, |y - s| ≤ δ) →
      (∀ s ∈ samples, ‖𝓕 f s‖ ≤ M) →
      ∀ y : ℝ, ‖𝓕 f y‖ ≤ max
        (M + (2 * Real.pi * ∫ x : ℝ, ‖x • f x‖) * δ)
        ((∫ x : ℝ, ‖deriv f x‖) / (2 * Real.pi * R)) := by
  intro f hf hd hdi hxf R δ M samples hR hnet hM y
  set C := 2 * Real.pi * ∫ x : ℝ, ‖x • f x‖ with hC
  have hderiv : ∀ w, HasDerivAt (𝓕 f) (𝓕 (fun x : ℝ ↦ (-2 * Real.pi * I * x) • f x) w) w :=
    fun w => Real.hasDerivAt_fourier hf hxf w
  have hbound : ∀ w, ‖deriv (𝓕 f) w‖ ≤ C := by
    intro w
    rw [(hderiv w).deriv]
    refine (four_le _ w).trans (le_of_eq ?_)
    rw [hC, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg,
      Complex.norm_I, Complex.norm_ofNat, mul_one]
    rw [abs_of_pos Real.pi_pos, norm_smul, Real.norm_eq_abs]
    ring
  rcases le_or_gt (|y|) R with hy | hy
  · obtain ⟨s, hs, hys⟩ := hnet y hy
    refine le_trans ?_ (le_max_left _ _)
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hderiv x).differentiableAt) (fun x _ => hbound x) convex_univ
      (Set.mem_univ s) (Set.mem_univ y)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hbound 0)
    have h1 : ‖𝓕 f y‖ ≤ ‖𝓕 f s‖ + ‖𝓕 f y - 𝓕 f s‖ := by
      have := norm_add_le (𝓕 f s) (𝓕 f y - 𝓕 f s)
      rwa [add_sub_cancel] at this
    have h2 : C * ‖y - s‖ ≤ C * δ := by
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hys hC0
    linarith [hM s hs]
  · refine le_trans ?_ (le_max_right _ _)
    have hF := congrFun (Real.fourier_deriv hf hd hdi) y
    have h1 := four_le (deriv f) y
    rw [hF, norm_smul] at h1
    have hn : ‖(2 * Real.pi * I * (y : ℂ))‖ = 2 * Real.pi * |y| := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        Complex.norm_ofNat, mul_one]
      rw [abs_of_pos Real.pi_pos]
    rw [hn] at h1
    have hpR : 0 < 2 * Real.pi * R := by positivity
    rw [le_div_iff₀ hpR]
    have hyR : R ≤ |y| := hy.le
    have : ‖𝓕 f y‖ * (2 * Real.pi * R) ≤ 2 * Real.pi * |y| * ‖𝓕 f y‖ := by
      have := mul_le_mul_of_nonneg_left hyR (by positivity : (0:ℝ) ≤ 2 * Real.pi * ‖𝓕 f y‖)
      nlinarith
    linarith

end OMA.X_mo_98263

theorem OMA.solution : type_of% @OMA.S_mo_98263.main := OMA.X_mo_98263.X_main
