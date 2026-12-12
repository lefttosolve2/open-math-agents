import OMAStatements.S_mse_507451
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_507451.main := by
  intro p q hp hq hqp hq5
  have h2 : ∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 % 24 = 1 := by
    intro r hr h5
    have n2 : ¬ 2 ∣ r := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
      omega
    have n3 : ¬ 3 ∣ r := fun h => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h
      omega
    rw [sq, Nat.mul_mod]
    have : r % 24 < 24 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : r % 24 <;> omega
  have a := h2 p hp (by omega)
  have b := h2 q hq hq5
  have hle : q ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hqp 2
  exact (Nat.modEq_iff_dvd' hle).mp (b.trans a.symm)
