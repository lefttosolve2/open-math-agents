import OMAStatements.S_mo_336955
import Mathlib

/-!
A power of a prime has exactly k + 1 divisors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336955.main := by
  intro p k hp
  rw [Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range]
