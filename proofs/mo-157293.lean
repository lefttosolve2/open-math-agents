import OMAStatements.S_mo_157293
import Mathlib

/-!
Direct verification. Nonvanishing from q x * q (-x) = q 0 = 1; integrability since the integrand is
continuous with compact support for a Haar measure; linearity from linearity of the integral; in the
unitary case q (-x) = (q x)⁻¹ = conj (q x). The exponential weights are handled by unfolding.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq h0 hmul
    have hne : ∀ x, q x ≠ 0 := fun x hx => by
      have h := hmul x (-x)
      rw [add_neg_cancel, h0, hx, zero_mul] at h
      exact one_ne_zero h
    have hint : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
        Integrable (fun x => f x * q (-x)) μ := fun f hf hcs =>
      (hf.mul (hq.comp continuous_neg)).integrable_of_hasCompactSupport
        (hcs.mul_right (f' := fun x => q (-x)))
    refine ⟨hne, hint, ?_, ?_⟩
    · intro f g hf hcf hg hcg a b
      show ∫ x, (a * f x + b * g x) * q (-x) ∂μ =
        a * ∫ x, f x * q (-x) ∂μ + b * ∫ x, g x * q (-x) ∂μ
      have e : (fun x => (a * f x + b * g x) * q (-x)) =
          fun x => a * (f x * q (-x)) + b * (g x * q (-x)) := by
        funext x
        ring
      rw [e, integral_add ((hint f hf hcf).const_mul a) ((hint g hg hcg).const_mul b),
        integral_const_mul, integral_const_mul]
    · intro hnorm f
      show ∫ x, f x * q (-x) ∂μ = ∫ x, f x * star (q x) ∂μ
      congr 1
      funext x
      congr 1
      have h1 : q (-x) * q x = 1 := by rw [← hmul, neg_add_cancel, h0]
      have h2 : star (q x) * q x = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hnorm x, Complex.ofReal_one, one_pow]
      exact mul_right_cancel₀ (hne x) (h1.trans h2.symm)
  · intro n z
    refine ⟨?_, ?_, ?_, ?_⟩
    · show Continuous fun x : Fin n → ℝ => Complex.exp (∑ i, z i * (x i : ℂ))
      fun_prop
    · simp [OMA.S_mo_157293.weight]
    · intro x y
      simp only [OMA.S_mo_157293.weight, Pi.add_apply, Complex.ofReal_add, mul_add,
        Finset.sum_add_distrib, Complex.exp_add]
    · intro f
      show ∫ x, f x * Complex.exp (∑ i, z i * (((-x) i : ℝ) : ℂ)) =
        ∫ x, f x * Complex.exp (-∑ i, z i * (x i : ℂ))
      simp only [Pi.neg_apply, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  · intro s f
    show ∫ x : ℝ, f x * Complex.exp (s * ((-x : ℝ) : ℂ)) = ∫ x : ℝ, f x * Complex.exp (-(s * x))
    simp only [Complex.ofReal_neg, mul_neg]
