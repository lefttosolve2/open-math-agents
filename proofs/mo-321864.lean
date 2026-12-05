import OMAStatements.S_mo_321864
import Mathlib

open OMA.S_mo_321864

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
  · apply orderOf_eq_prime
    · decide +kernel
    · decide +kernel
