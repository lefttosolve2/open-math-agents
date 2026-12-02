import OMAStatements.S_mo_499779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499779.main := by
  refine ⟨by decide, ?_⟩
  intro p hp h
  rcases h with h | h
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h))
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h))
