import OMAStatements.S_mse_3371052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3371052.main := by
  intro n hn hp
  rw [sq] at hp
  have h9 : 3 * 3 ≤ n * n := Nat.mul_le_mul hn hn
  have h2 : ¬ 2 ∣ n * n + 1 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h5 : ¬ 5 ∣ n * n + 1 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h
    omega
  have hs : (n * n) % 10 = ((n % 10) * (n % 10)) % 10 := Nat.mul_mod _ _ _
  have hlt := Nat.mod_lt n (show 10 > 0 by norm_num)
  generalize n % 10 = r at hs hlt ⊢
  interval_cases r <;> omega
