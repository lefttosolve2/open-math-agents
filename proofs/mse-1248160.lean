import OMAStatements.S_mse_1248160
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1248160.main := by
  intro p hp hq
  by_contra hne
  have h3 : ¬ 3 ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hmod : (p ^ 2 + 2) % 3 = 0 := by
    have : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases this with h | h <;> rw [Nat.add_mod, Nat.pow_mod, h] <;> norm_num
  have hd : 3 ∣ p ^ 2 + 2 := Nat.dvd_of_mod_eq_zero hmod
  have heq : p ^ 2 + 2 = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd).symm
  have h1 : p ^ 2 = 1 := by omega
  nlinarith [hp.two_le]
