import OMAStatements.S_mo_215359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215359.main :=
  fun _ hp => Nat.totient_prime hp
