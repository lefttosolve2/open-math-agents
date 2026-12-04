import OMAStatements.S_mo_280634
import Mathlib
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [OMA.S_mo_280634.f, sq] <;>
  simp only [derivative_mul, derivative_X, derivative_sub, derivative_C,
    derivative_pow, derivative_one, eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_add,
    eval_one, eval_zero, eval_natCast, map_natCast, Nat.cast_ofNat, mul_zero, zero_mul, add_zero,
    zero_add, sub_zero, mul_one, one_mul] <;> norm_num <;> ring
