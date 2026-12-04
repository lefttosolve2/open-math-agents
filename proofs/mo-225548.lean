import OMAStatements.S_mo_225548
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [sq, Complex.mul_re, Complex.mul_im] at h1 h2
  by_contra hb
  have hab : z.re * z.im = 0 := by
    have e : z.re * z.im * (2 + 2 * k ^ 2) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp e with h | h
    · exact h
    · nlinarith [sq_nonneg k]
  have ha : z.re = 0 := (mul_eq_zero.mp hab).resolve_right hb
  rw [ha] at h1
  nlinarith [sq_nonneg k, sq_nonneg z.im, mul_nonneg (sq_nonneg k) (sq_nonneg z.im)]
