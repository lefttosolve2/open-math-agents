import OMAStatements.S_mo_354786
import Mathlib

/-!
# Proof of MO 354786: Infinitude of primes

Direct application of `Nat.infinite_setOf_prime`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354786.main :=
  Nat.infinite_setOf_prime
