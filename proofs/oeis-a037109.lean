import OMAStatements.S_oeis_a037109
import Mathlib

open OMA.S_oeis_a037109 

theorem OMA.solution : type_of% @OMA.S_oeis_a037109.main := by
  refine ⟨fun n => a037109Step^[n] 3, ⟨rfl, fun n => Function.iterate_succ_apply' _ _ _⟩, ?_⟩
  rintro b ⟨h0, hs⟩
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs, ih, Function.iterate_succ_apply']
