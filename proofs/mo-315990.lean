import OMAStatements.S_mo_315990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315990.main := by
  intro n
  obtain ⟨p, h1, h2⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, h2, h1⟩
