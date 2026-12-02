import OMAStatements.S_mo_280607
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h1 := congrArg (Polynomial.eval (1 : ℚ)) h
  have h2 := congrArg (Polynomial.eval (-1 : ℚ)) h
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at h1 h2
  have e : (1 - (1 : ℚ) ^ 2) ^ n = (1 - (-1 : ℚ) ^ 2) ^ n := by norm_num
  linarith
