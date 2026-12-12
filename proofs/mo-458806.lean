import OMAStatements.S_mo_458806
import Mathlib

/-!
An integer divisible by no prime is a unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    by_contra hz
    have hne : z.natAbs ≠ 1 := by
      intro h1
      exact hz (Int.natAbs_eq_iff.mp h1)
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    exact h p hp (Int.natCast_dvd.mpr hdvd)
  · rintro (rfl | rfl)
    · intro p hp hd
      have h1 : p ∣ 1 := Int.ofNat_dvd.mp (by simpa using hd)
      exact hp.ne_one (Nat.dvd_one.mp h1)
    · intro p hp hd
      have h1 : (p : ℤ) ∣ (1 : ℤ) := dvd_neg.mp hd
      have h2 : p ∣ 1 := Int.ofNat_dvd.mp (by simpa using h1)
      exact hp.ne_one (Nat.dvd_one.mp h2)
