import OMAStatements.S_mo_458806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458806.main := by
  intro z
  constructor
  · intro h
    have h1 : z.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      exact h p hp (Int.natCast_dvd.mpr hdvd)
    omega
  · intro hz p hp hdvd
    have h2 : p ∣ z.natAbs := Int.natCast_dvd.mp hdvd
    have h3 : z.natAbs = 1 := by rcases hz with rfl | rfl <;> rfl
    rw [h3] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
