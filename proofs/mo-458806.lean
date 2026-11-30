import OMAStatements.S_mo_458806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    have hu : z.natAbs = 1 := by
      by_contra hne
      have hp := Nat.minFac_prime hne
      apply h _ hp
      have : (z.natAbs.minFac : ℤ) ∣ (z.natAbs : ℤ) := by exact_mod_cast Nat.minFac_dvd _
      exact (Int.dvd_natAbs).1 this
    rcases Int.natAbs_eq z with h1 | h1 <;> rw [hu] at h1 <;> simp [h1]
  · rintro (rfl | rfl) p hp hd
    · exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)
    · have : (p : ℤ) ∣ 1 := by simpa using hd
      exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
