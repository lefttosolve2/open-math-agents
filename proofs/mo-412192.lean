import OMAStatements.S_mo_412192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412192.main := by
  constructor
  · norm_num
  · intro p hp
    have hp' : Prime p := Nat.prime_iff.mp hp
    have h2 : (p ∣ (2 : ℕ)) ↔ p = 2 := by
      rw [Nat.dvd_prime (by decide : Nat.Prime 2)]
      simp [hp.ne_one]
    have h3 : (p ∣ (3 : ℕ)) ↔ p = 3 := by
      rw [Nat.dvd_prime (by decide : Nat.Prime 3)]
      simp [hp.ne_one]
    have h5 : (p ∣ (5 : ℕ)) ↔ p = 5 := by
      rw [Nat.dvd_prime (by decide : Nat.Prime 5)]
      simp [hp.ne_one]
    have hfac : (162000 : ℕ) = 2 ^ 4 * 3 ^ 4 * 5 ^ 3 := by norm_num
    rw [hfac]
    simp only [hp.dvd_mul,
      hp'.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0),
      hp'.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      h2, h3, h5]
    tauto
