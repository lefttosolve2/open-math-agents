import OMAStatements.S_mo_225548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have h' : ((1 + k ^ 2 : ℝ) : ℂ) * (z * z) = 1 := by
    push_cast
    linear_combination h
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.one_re] at hre
  rw [Complex.im_ofReal_mul, Complex.mul_im, Complex.one_im] at him
  by_contra hy
  have hpos : (0 : ℝ) < 1 + k ^ 2 := by positivity
  have h1 : z.re * z.im + z.im * z.re = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · exact absurd h0 hpos.ne'
    · exact h0
  have hx : z.re = 0 := by
    have h2 : z.re * z.im = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_right hy
  rw [hx] at hre
  nlinarith [mul_self_nonneg z.im, mul_nonneg hpos.le (mul_self_nonneg z.im)]
