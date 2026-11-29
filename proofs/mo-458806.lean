import OMAStatements.S_mo_458806
import Mathlib

open OMA.S_mo_458806

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    have : z.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      exact h p hp (Int.natCast_dvd.mpr hd)
    omega
  · rintro (rfl | rfl) p hp hd
    · exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)
    · have : (p : ℤ) ∣ 1 := by simpa using hd
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
