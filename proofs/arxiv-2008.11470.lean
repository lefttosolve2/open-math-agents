import OMAStatements.S_arxiv_2008_11470
import Mathlib

/-!
For `z = 0` the integrand is `1` and the integral is `2`. For `z ≠ 0`, with `c = i π z ≠ 0`, the
integral of `exp (c r)` over `[-1, 1]` is `(exp c - exp (-c)) / c`, and
`sin (π z) = (exp (-c) - exp c) * i / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470.main := by
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [if_pos rfl]
    have h0 : ∀ r : ℝ, Complex.exp (Complex.I * (Real.pi : ℂ) * 0 * (r : ℂ)) = 1 := by
      intro r
      rw [mul_zero, zero_mul, Complex.exp_zero]
    simp only [h0]
    rw [intervalIntegral.integral_const]
    norm_num
  · rw [if_neg hz]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : Complex.I * (Real.pi : ℂ) * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero hπ) hz
    have h := integral_exp_mul_complex (a := -1) (b := 1) hc
    simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg] at h
    rw [h, Complex.sin]
    have e1 : -((Real.pi : ℂ) * z) * Complex.I = -(Complex.I * (Real.pi : ℂ) * z) := by ring
    have e2 : (Real.pi : ℂ) * z * Complex.I = Complex.I * (Real.pi : ℂ) * z := by ring
    rw [e1, e2, div_div, div_div,
      div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero hπ hz)) (mul_ne_zero hc two_ne_zero)]
    linear_combination (2 * (Real.pi : ℂ) * z * (Complex.exp (-(Complex.I * (Real.pi : ℂ) * z))
      - Complex.exp (Complex.I * (Real.pi : ℂ) * z))) * Complex.I_sq
