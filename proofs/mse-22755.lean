import OMAStatements.S_mse_22755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_22755.main := by
  intro x
  have e : 10 ^ x = 2 ^ x * 5 ^ x := by
    rw [← mul_pow]
    norm_num
  have hc : Nat.Coprime (2 ^ x) (5 ^ x) := Nat.Coprime.pow x x (by norm_num)
  rw [e, Nat.Coprime.card_divisors_mul hc, Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow (by norm_num : Nat.Prime 5)]
  simp only [Finset.card_map, Finset.card_range]
  ring
