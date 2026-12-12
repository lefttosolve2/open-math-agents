import OMAStatements.S_mse_1492540
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1492540.main := by
  intro p hp h2 h5
  have hp2 : ¬ 2 ∣ p := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hp5 : ¬ 5 ∣ p := fun h => h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h).symm
  have key : p ^ 2 % 10 = 1 ∨ p ^ 2 % 10 = 9 := by
    rw [Nat.pow_mod]
    have : p % 10 < 10 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 10 <;> first | omega | norm_num
  rcases key with k | k
  · right; omega
  · left; omega
