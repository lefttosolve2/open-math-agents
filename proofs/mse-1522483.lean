import OMAStatements.S_mse_1522483
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1522483.main := by
  intro a b c ha hb hc z h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hre him
  by_contra hx
  push_neg at hx
  have hpos : 0 < 2 * a * z.re + b := by nlinarith
  have h1 : z.im * (2 * a * z.re + b) = 0 := by linear_combination him
  have h2 : z.im = 0 := (mul_eq_zero.mp h1).resolve_right hpos.ne'
  rw [h2] at hre
  nlinarith [mul_nonneg hx hx, mul_nonneg ha.le (mul_nonneg hx hx), mul_nonneg hb.le hx]
