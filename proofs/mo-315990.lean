import OMAStatements.S_mo_315990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315990.main := fun n => by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, hp', by omega⟩
