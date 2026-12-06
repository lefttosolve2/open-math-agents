import OMAStatements.S_mo_225548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at h1 h2
  nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg k, sq_nonneg (z.re*z.im)]
