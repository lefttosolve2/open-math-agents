import OMAStatements.S_mse_3191893
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3191893.main := by
  intro p hp
  haveI := Fact.mk hp
  constructor
  · intro h
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at hz
    rw [ZMod.pow_card] at hz
    have h99 : ((99 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hz
    have hd := (ZMod.natCast_eq_zero_iff 99 p).mp h99
    have hd2 : p ∣ 3 ^ 2 * 11 := by norm_num; exact hd
    rcases (Nat.Prime.dvd_mul hp).mp hd2 with h3 | h11
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h11
  · rintro (rfl | rfl) <;> decide
