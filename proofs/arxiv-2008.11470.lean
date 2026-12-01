import OMAStatements.S_arxiv_2008_11470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_11470.main := by
  intro z
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [if_neg hz]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpz : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero hpi hz
    have hc : Complex.I * (Real.pi : ℂ) * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero hpi) hz
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    rw [integral_exp_mul_complex hc]
    have hs : Complex.sin ((Real.pi : ℂ) * z) =
        (Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) -
          Complex.exp ((Real.pi : ℂ) * z * Complex.I)) * Complex.I / 2 := by
      rw [← Complex.two_sin ((Real.pi : ℂ) * z)]
      ring
    have e1 : Complex.I * (Real.pi : ℂ) * z * ((1 : ℝ) : ℂ) =
        (Real.pi : ℂ) * z * Complex.I := by
      push_cast
      ring
    have e2 : Complex.I * (Real.pi : ℂ) * z * ((-1 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * z) * Complex.I := by
      push_cast
      ring
    rw [hs, e1, e2]
    generalize Complex.exp (-((Real.pi : ℂ) * z) * Complex.I) = A
    generalize Complex.exp ((Real.pi : ℂ) * z * Complex.I) = B
    rw [div_div, div_div, div_eq_div_iff (mul_ne_zero h2 hpz) (mul_ne_zero hc h2)]
    linear_combination ((A - B) * 2 * (Real.pi : ℂ) * z) * Complex.I_mul_I
