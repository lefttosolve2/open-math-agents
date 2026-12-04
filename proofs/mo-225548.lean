import OMAStatements.S_mo_225548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hr hi
  by_contra hy
  have hx : z.re = 0 := by
    have : z.re * z.im * (2 + 2 * k ^ 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd h'' hy
    · nlinarith [sq_nonneg k]
  rw [hx] at hr
  nlinarith [sq_nonneg k, sq_nonneg z.im, mul_nonneg (sq_nonneg k) (sq_nonneg z.im)]
