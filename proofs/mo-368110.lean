import OMAStatements.S_mo_368110
import Mathlib

open OMA.S_mo_368110 

theorem OMA.solution : type_of% @OMA.S_mo_368110.main := fun p hp => by rw [Nat.totient_prime hp]
