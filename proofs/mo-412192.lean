import OMAStatements.S_mo_412192
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412192.main := by
  refine ⟨by norm_num, ?_⟩
  intro p hp
  constructor
  · intro h
    have e : (162000 : ℕ) = 2 ^ 4 * 3 ^ 4 * 5 ^ 3 := by norm_num
    rw [e] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
      · right
        left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)
    · right
      right
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow h)
  · rintro (rfl | rfl | rfl) <;> norm_num
