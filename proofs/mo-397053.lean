import OMAStatements.S_mo_397053
import Mathlib

open OMA.S_mo_397053 in
theorem OMA.solution : type_of% @OMA.S_mo_397053.main := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [step, Prod.mk.injEq, true_and]
    rw [Nat.fib_add_two, add_comm]
