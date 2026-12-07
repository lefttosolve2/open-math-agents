import OMAStatements.S_mo_336955
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #192159 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_336955.main := by
  intro p k hp
  rw [Nat.divisors_prime_pow hp]
  simp
