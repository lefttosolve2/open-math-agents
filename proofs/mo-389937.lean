import OMAStatements.S_mo_389937

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_389937.main := by
  intro H _ _ u p μ _ γ _ hgap hmass horbit t ht
  have hle : ∀ᵐ x ∂μ, Real.exp (-2 * t * x) ≤ Real.exp (-2 * t * γ) :=
    hgap.mono (fun x hx => Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr hx)]))
  have hf : Integrable (fun x : ℝ => Real.exp (-2 * t * x)) μ := by
    apply (integrable_const (Real.exp (-2 * t * γ))).mono'
    · fun_prop
    · exact hle.mono fun x hx => by simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hx
  have hs := integral_mono_ae hf (integrable_const (Real.exp (-2 * t * γ))) hle
  rw [← horbit t ht, integral_const, smul_eq_mul, hmass] at hs
  have he : Real.exp (-2 * t * γ) = Real.exp (-γ * t) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hs
  have hr : 0 ≤ Real.exp (-γ * t) * ‖u 0 - p‖ :=
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by decide) hr (by simpa [mul_pow, mul_comm] using hs)

