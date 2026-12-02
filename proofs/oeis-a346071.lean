import OMAStatements.S_oeis_a346071
import Mathlib

open OMA.S_oeis_a346071

theorem OMA.solution : type_of% @OMA.S_oeis_a346071.main := by
  intro t ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact ⟨by omega, by omega, by omega, by ring⟩
    | omega
