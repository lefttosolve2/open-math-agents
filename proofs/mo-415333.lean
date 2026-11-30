import OMAStatements.S_mo_415333
import Mathlib

-- `sin (2t) = 2 sin t cos t` with `t = 2^(n+1)`, and `cos (2u) = 1 - 2 sin² u` with `u = 2^n`.

theorem OMA.solution : type_of% @OMA.S_mo_415333.main := by
  intro n
  rw [pow_succ (2 : ℝ) (n + 1), mul_comm _ (2 : ℝ), Real.sin_two_mul, pow_succ (2 : ℝ) n,
    mul_comm _ (2 : ℝ), Real.cos_two_mul, Real.cos_sq']
  ring
