import OMAStatements.S_mo_280566
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν hcop
  have htot : Nat.totient (2 ^ ν) = 2 ^ (ν - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two hν]
    simp
  rw [← htot]
  exact Nat.ModEq.pow_totient hcop
