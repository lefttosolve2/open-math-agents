import OMAStatements.S_mo_338454
import Mathlib

/-!
The integrand equals exp((-s) t) - exp((-s-1) t). Both exponentials are integrable on (0, ∞)
because the real parts of -s and -s-1 are negative, and their integrals are 1/s and 1/(s+1).
Their difference is 1/(s(s+1)).
-/

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have hf : ∀ t : ℝ, Complex.exp (-s * t) * (1 - Complex.exp (-t)) =
      Complex.exp (-s * t) - Complex.exp ((-s - 1) * t) := by
    intro t
    rw [show (-s - 1) * (t : ℂ) = -s * t + -t by ring, Complex.exp_add]
    ring
  have hr1 : (-s).re < 0 := by
    rw [Complex.neg_re]
    linarith
  have hr2 : (-s - 1).re < 0 := by
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  simp only [hf]
  rw [MeasureTheory.integral_sub (integrableOn_exp_mul_complex_Ioi hr1 0)
    (integrableOn_exp_mul_complex_Ioi hr2 0), integral_exp_mul_complex_Ioi hr1,
    integral_exp_mul_complex_Ioi hr2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_irrefl _ hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hn0 : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hn1 : -s - 1 ≠ 0 := by
    intro h
    apply hs1
    linear_combination -h
  rw [div_sub_div _ _ hn0 hn1, div_eq_div_iff (mul_ne_zero hn0 hn1) (mul_ne_zero hs0 hs1)]
  ring
