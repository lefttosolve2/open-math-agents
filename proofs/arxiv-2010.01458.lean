import OMAStatements.S_arxiv_2010_01458
import Mathlib

namespace OMA.PFShift

/-- Translation invariance of Lebesgue measure: shifting the activation by `a⁻¹ * ξ`
multiplies its Fourier integral at frequency `a` by the phase `exp (ξ * I)`. -/
theorem shift_integral (σ : ℝ → ℂ) (a ξ : ℝ) (ha : a ≠ 0) :
    ∫ b : ℝ, σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * b * Complex.I)
      = (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I))
          * Complex.exp ((ξ : ℂ) * Complex.I) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h1 := MeasureTheory.integral_add_left_eq_self (μ := MeasureTheory.volume)
    (fun t : ℝ => σ t *
      Complex.exp (-(a : ℂ) * ((t : ℂ) - ((a⁻¹ * ξ : ℝ) : ℂ)) * Complex.I))
    (a⁻¹ * ξ)
  have h2 : (fun b : ℝ => σ (a⁻¹ * ξ + b) * Complex.exp (-(a : ℂ) * b * Complex.I))
      = (fun x : ℝ => σ (a⁻¹ * ξ + x) *
          Complex.exp (-(a : ℂ) * (((a⁻¹ * ξ + x : ℝ) : ℂ) - ((a⁻¹ * ξ : ℝ) : ℂ))
            * Complex.I)) := by
    funext b
    have e : -(a : ℂ) * (((a⁻¹ * ξ + b : ℝ) : ℂ) - ((a⁻¹ * ξ : ℝ) : ℂ)) * Complex.I
        = -(a : ℂ) * b * Complex.I := by
      push_cast
      ring
    rw [e]
  have h3 : (fun t : ℝ => σ t *
        Complex.exp (-(a : ℂ) * ((t : ℂ) - ((a⁻¹ * ξ : ℝ) : ℂ)) * Complex.I))
      = (fun t : ℝ => σ t * Complex.exp (-(a : ℂ) * t * Complex.I)
          * Complex.exp ((ξ : ℂ) * Complex.I)) := by
    funext t
    have e : -(a : ℂ) * ((t : ℂ) - ((a⁻¹ * ξ : ℝ) : ℂ)) * Complex.I
        = -(a : ℂ) * t * Complex.I + (ξ : ℂ) * Complex.I := by
      push_cast
      have c : (a : ℂ) * ((a : ℂ)⁻¹ * ξ) = ξ := by
        rw [← mul_assoc, mul_inv_cancel₀ haC, one_mul]
      linear_combination Complex.I * c
    rw [e, Complex.exp_add]
    exact (mul_assoc _ _ _).symm
  rw [h2, h1, h3, MeasureTheory.integral_mul_const]

end OMA.PFShift

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01458.main := by
  intro σ a ξ ha hF
  unfold OMA.S_arxiv_2010_01458.activationFourier at hF ⊢
  rw [OMA.PFShift.shift_integral σ a ξ ha]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hF0 : (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) ≠ 0 := by
    intro h
    apply hF
    rw [h, mul_zero]
  generalize (∫ t : ℝ, σ t * Complex.exp (-(a : ℂ) * t * Complex.I)) = F at hF0 ⊢
  field_simp
