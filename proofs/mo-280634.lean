import OMAStatements.S_mo_280634
import Mathlib

open Polynomial

 theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  unfold OMA.S_mo_280634.f
  simp only [eval_mul, eval_X, eval_sub, eval_ofNat, sub_self, pow_two, mul_zero,
    derivative_mul, derivative_sub, derivative_X, derivative_ofNat, eval_add,
    eval_pow, eval_one, eval_zero]
  norm_num
  ring
