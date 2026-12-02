import OMAStatements.S_mo_280607
import Mathlib.Tactic.NormNum

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have he := congrArg (Polynomial.eval (-1 : ℚ)) h
  cases n <;>
    norm_num [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul_X_pow, pow_succ] at he
