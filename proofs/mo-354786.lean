import OMAStatements.S_mo_354786
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354786.main := by
  refine Set.infinite_of_not_bddAbove fun ⟨n, hn⟩ => ?_
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (n + 1)
  have hle : p ≤ n := hn hprime
  omega
