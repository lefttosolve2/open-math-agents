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
    have := congrArg Complex.re h
    simp at this
    linarith
  have e : ∀ t : ℝ, Complex.exp (-s * t) * (1 - Complex.exp (-t)) = Complex.exp ((-s) * t) - Complex.exp ((-(s + 1)) * t) := by
    intro t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [e]
  have r1 : (-s).re < 0 := by simp; linarith
  have r2 : (-(s + 1)).re < 0 := by simp; linarith
  rw [MeasureTheory.integral_sub (integrableOn_exp_mul_complex_Ioi r1 0) (integrableOn_exp_mul_complex_Ioi r2 0),
    integral_exp_mul_complex_Ioi r1 0, integral_exp_mul_complex_Ioi r2 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  field_simp
  ring
