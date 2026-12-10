import OMAStatements.S_mo_311345
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [OMA.S_mo_311345.P, Finset.sum_range_succ, Nat.choose] <;>
    ring_nf <;> simp [map_ofNat] <;> ring
