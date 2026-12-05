import OMAStatements.S_arxiv_2611_25844
import Mathlib

/-!
Let r = radius x > 0, so that z / sqrt (1 - x²) = z * r. If z = 0 the integrand is 1 and the
quotient is 2 r / (2 r) = 1 = sinc 0. Otherwise the integrand is exp (c ξ) with c = z I, whose
integral over [-r, r] is (exp (i z r) - exp (-i z r)) / (i z) = 2 sin (z r) / z, and dividing by
2 r gives sin (z r) / (z r) = sinc (z r).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25844.main := by
  intro x z hx
  obtain ⟨hx1, hx2⟩ := hx
  have hpos : 0 < 1 - x ^ 2 := by nlinarith
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.2 hpos
  set r := OMA.S_arxiv_2611_25844.radius x with hr
  have hrpos : 0 < r := by rw [hr, OMA.S_arxiv_2611_25844.radius]; positivity
  have hzr : z / Real.sqrt (1 - x ^ 2) = z * r := by
    rw [hr, OMA.S_arxiv_2611_25844.radius]; ring
  rw [hzr]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, intervalIntegral.integral_const,
      Real.sinc_zero, Complex.ofReal_one, sub_neg_eq_add]
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  · have hc : z * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hz) Complex.I_ne_zero
    have hzr0 : z * r ≠ 0 := mul_ne_zero hz hrpos.ne'
    have hint : (∫ ξ in -r..r, Complex.exp ((z * ξ : ℝ) * Complex.I)) =
        ∫ ξ in -r..r, Complex.exp ((z * Complex.I) * ξ) := by
      apply intervalIntegral.integral_congr
      intro ξ _
      simp only
      push_cast
      ring_nf
    rw [hint, integral_exp_mul_complex hc, Real.sinc_of_ne_zero hzr0]
    have e1 : Complex.exp (z * Complex.I * ((r : ℝ) : ℂ)) =
        Complex.cos (z * r) + Complex.sin (z * r) * Complex.I := by
      rw [← Complex.exp_mul_I]; ring_nf
    have e2 : Complex.exp (z * Complex.I * ((-r : ℝ) : ℂ)) =
        Complex.cos (z * r) - Complex.sin (z * r) * Complex.I := by
      rw [show z * Complex.I * ((-r : ℝ) : ℂ) = -((z * r : ℂ)) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [e1, e2]
    push_cast
    have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    field_simp
    ring
