import OMAStatements.S_mo_280566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  have ht := Nat.ModEq.pow_totient h
  rwa [Nat.totient_prime_pow Nat.prime_two hν, show 2 - 1 = 1 by decide, mul_one] at ht
