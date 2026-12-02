import OMAStatements.S_mo_136886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  unfold OMA.S_mo_136886.smooth
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      exfalso
      obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (z + 1)
      have := h p hp2 (by simp)
      omega
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      exfalso
      obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (z + 1)
      have := h p hp2 (by simp)
      omega
    exact ⟨fun p hp hd => h p hp (dvd_mul_of_dvd_left hd b),
      fun p hp hd => h p hp (dvd_mul_of_dvd_right hd a)⟩
  · rintro ⟨h1, h2⟩ p hp hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact h1 p hp h
    · exact h2 p hp h
