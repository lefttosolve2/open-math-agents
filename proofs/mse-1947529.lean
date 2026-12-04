import OMAStatements.S_mse_1947529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1947529.main := by
  intro p hp h7
  have h2 : ¬ 2 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
    omega
  have h5 : ¬ 5 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd
    omega
  have key : ∀ r < 240, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ^ 4 % 240 = 1 := by decide +kernel
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  exact key (p % 240) (Nat.mod_lt p (by norm_num)) (by omega) (by omega) (by omega)
