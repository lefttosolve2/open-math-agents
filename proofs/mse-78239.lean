import OMAStatements.S_mse_78239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_78239.main := by
  intro a b ha hb hab
  have h3a : 3 ∣ 2 ^ a + 1 := by
    have := ha.nat_add_dvd_pow_add_pow 2 1
    simpa using this
  have h3b : 3 ∣ 2 ^ b + 1 := by
    have := hb.nat_add_dvd_pow_add_pow 2 1
    simpa using this
  have hsq : ∀ m : ℕ, 2 ^ m + 1 ∣ 2 ^ (2 * m) - 1 := by
    intro m
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ m = k + 1 := ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
    have e : 2 ^ (2 * m) = (k + 1) * (k + 1) := by rw [two_mul, pow_add, hk]
    have e2 : (k + 1) * (k + 1) = (k + 2) * k + 1 := by ring
    refine ⟨k, ?_⟩
    rw [e, e2, Nat.add_sub_cancel, hk] <;> ring
  have h1 : Nat.gcd (2 ^ a + 1) (2 ^ b + 1) ∣ Nat.gcd (2 ^ (2 * a) - 1) (2 ^ (2 * b) - 1) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (hsq a)) ((Nat.gcd_dvd_right _ _).trans (hsq b))
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hab] at h1
  norm_num at h1
  exact Nat.dvd_antisymm h1 (Nat.dvd_gcd h3a h3b)
