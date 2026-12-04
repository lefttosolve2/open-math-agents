import OMAStatements.S_mo_338454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have ha1 : (-s).re < 0 := by
    rw [Complex.neg_re]
    linarith
  have ha2 : (-(s + 1)).re < 0 := by
    rw [Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  have h1 := integrableOn_exp_mul_complex_Ioi ha1 0
  have h2 := integrableOn_exp_mul_complex_Ioi ha2 0
  have key : ∀ t : ℝ, Complex.exp (-s * t) * (1 - Complex.exp (-t)) =
      Complex.exp (-s * t) - Complex.exp (-(s + 1) * t) := by
    intro t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  have e1 := integral_exp_mul_complex_Ioi ha1 0
  have e2 := integral_exp_mul_complex_Ioi ha2 0
  simp_rw [key]
  rw [MeasureTheory.integral_sub h1 h2, e1, e2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring
