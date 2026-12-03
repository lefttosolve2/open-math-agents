import OMAStatements.S_mo_280634
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [OMA.S_mo_280634.f, pow_two, derivative_mul, derivative_X, derivative_C, derivative_sub,
      derivative_one, derivative_ofNat, derivative_add, derivative_zero, eval_mul, eval_add, eval_sub,
      eval_X, eval_C, eval_one, eval_zero, eval_ofNat, map_sub, map_one] <;> ring
