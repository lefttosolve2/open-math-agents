import OMAStatements.S_oeis_a328010
import Mathlib

open OMA.S_oeis_a328010

theorem OMA.solution : type_of% @OMA.S_oeis_a328010.main := by
  intro n
  show OMA.S_oeis_a328010.step^[n + 10] 17 = OMA.S_oeis_a328010.step^[n] 17
  rw [Function.iterate_add_apply]
  have h : OMA.S_oeis_a328010.step^[10] 17 = 17 := by decide
  rw [h]
