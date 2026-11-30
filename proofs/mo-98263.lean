import OMAStatements.S_mo_98263

open MeasureTheory Set
open scoped FourierTransform

private theorem fourier_bound (f : ℝ → ℂ) (y : ℝ) :
    ‖𝓕 f y‖ ≤ ∫ x : ℝ, ‖f x‖ := by
  rw [Real.fourier_real_eq]
  exact Fourier.norm_fourierIntegral_le_integral_norm _ _ _ _

private theorem factor_norm (x : ℝ) :
    ‖(2 : ℂ) * Real.pi * Complex.I * x‖ = 2 * Real.pi * |x| := by
  simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]

theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf hd hdi hmi R δ M samples hR hcover hsamples y
  let C : ℝ := 2 * Real.pi * ∫ x : ℝ, ‖x • f x‖
  have hC : 0 ≤ C := mul_nonneg (by positivity)
    (integral_nonneg fun x => norm_nonneg (x • f x))
  have hDeriv : ∀ x : ℝ, ‖deriv (𝓕 f) x‖ ≤ C := by
    intro x
    rw [Real.deriv_fourier hf hmi]
    apply (fourier_bound _ _).trans
    dsimp [C]
    rw [← integral_const_mul]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with z
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_assoc]
  by_cases hy : |y| ≤ R
  · obtain ⟨s, hs, hdif⟩ := hcover y hy
    have hLip : ‖𝓕 f y - 𝓕 f s‖ ≤ C * ‖y - s‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ => (Real.hasDerivAt_fourier hf hmi x).differentiableAt)
        (fun x _ => hDeriv x) convex_univ (mem_univ s) (mem_univ y)
    apply le_trans _ (le_max_left _ _)
    calc
      ‖𝓕 f y‖ ≤ ‖𝓕 f y - 𝓕 f s‖ + ‖𝓕 f s‖ := norm_le_norm_sub_add _ _
      _ ≤ C * |y - s| + M := add_le_add (by simpa [Real.norm_eq_abs] using hLip) (hsamples s hs)
      _ ≤ M + C * δ := by linarith [mul_le_mul_of_nonneg_left hdif hC]
  · apply le_trans _ (le_max_right _ _)
    have h' := fourier_bound (deriv f) y
    rw [Real.fourier_deriv hf hd hdi, norm_smul, factor_norm] at h'
    apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * R)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hy)) (by positivity : 0 ≤ 2 * Real.pi))
      (norm_nonneg _)).trans h'
