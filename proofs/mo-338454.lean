import OMAStatements.S_mo_338454
open MeasureTheory Set
open OMA.S_mo_338454
namespace OMAAux_S_mo_338454

theorem main_aux : ∀ (s : ℂ) (hs : 0 < s.re),
    (∫ t : ℝ in Ioi 0, Complex.exp (-s * t) * (1 - Complex.exp (-t))) =
      1 / (s * (s + 1))  := by
  intro s hs
  have h1 : (-s).re < 0 := by simpa using hs
  have h2 : (-(s + 1)).re < 0 := by
    rw [Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  have e : ∀ t : ℝ, Complex.exp (-s * t) * (1 - Complex.exp (-t)) =
      Complex.exp (-s * t) - Complex.exp (-(s + 1) * t) := by
    intro t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  have s0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have s1 : s + 1 ≠ 0 := by
    intro h
    rw [h, neg_zero, Complex.zero_re] at h2
    exact lt_irrefl _ h2
  simp only [e]
  rw [integral_sub (integrableOn_exp_mul_complex_Ioi h1 0) (integrableOn_exp_mul_complex_Ioi h2 0),
    integral_exp_mul_complex_Ioi h1, integral_exp_mul_complex_Ioi h2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring
end OMAAux_S_mo_338454

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by exact @OMAAux_S_mo_338454.main_aux
