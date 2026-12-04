import OMAReductions.R_Dickson_infinite_cousin_primes_R1
import Mathlib.Tactic
-- Step Dickson.infinite_cousin_primes.R1.H1: hypothesis H1 of reduction Dickson.infinite_cousin_primes.R1
-- Credit: @ehsanmok
-- Each k with 6k+1 and 6k+5 prime gives the cousin pair p = 6k+1, p + 4 = 6k+5; since such k are
-- unbounded, so are these p, and the set of cousin primes is not bounded above, hence infinite.

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R1.H1 := by
  intro h
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨k, hk, -, h1, h5⟩ := h M
  have hmem : 6 * k + 1 ∈ {p : ℕ | Prime p ∧ Prime (p + 4)} :=
    ⟨Nat.prime_iff.mp h1, by rw [show 6 * k + 1 + 4 = 6 * k + 5 by ring]; exact Nat.prime_iff.mp h5⟩
  have := hM hmem
  omega
