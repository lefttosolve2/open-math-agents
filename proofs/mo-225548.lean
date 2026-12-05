import OMAStatements.S_mo_225548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have hk : 0 < 1 + k ^ 2 := by positivity
  have hab : z.re * z.im * (1 + k ^ 2) = 0 := by nlinarith
  rcases mul_eq_zero.mp hab with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rw [h2] at hre
      nlinarith [sq_nonneg z.im, sq_nonneg k, mul_nonneg (sq_nonneg z.im) (sq_nonneg k)]
    · exact h2
  · nlinarith
