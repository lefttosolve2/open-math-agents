import OMAStatements.S_mse_1958723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1958723.main := by
  intro p hp h2 h5
  have hp2 : ¬ 2 ∣ p := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hp5 : ¬ 5 ∣ p := fun h => h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h).symm
  have hm : p ^ 2 % 10 = (p % 10) ^ 2 % 10 := Nat.pow_mod p 2 10
  have hr : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  generalize p ^ 2 = q at hm ⊢
  rcases hr with h | h | h | h <;> rw [h] at hm <;> norm_num at hm <;> omega
