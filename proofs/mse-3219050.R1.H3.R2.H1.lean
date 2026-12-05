import OMAReductions.R_mse_3219050_R1_H3_R2

-- Step mse-3219050.R1.H3.R2.H1: hypothesis H1 of reduction mse-3219050.R1.H3.R2
-- Credit: @Asynonymous
-- An odd exponent dividing n makes the sum factor by the sum of the corresponding roots.

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R2.H1 := by
  intro n a d ha hd hodd hdn hp
  obtain ⟨k, rfl⟩ := hdn
  have hdvd : 2 ^ k + a ∣ 2 ^ (d * k) + a ^ d := by
    have h := hodd.nat_add_dvd_pow_add_pow (2 ^ k) a
    have hpow : (2 ^ k) ^ d = 2 ^ (d * k) := by
      rw [← pow_mul, Nat.mul_comm]
    simpa only [hpow] using h
  have hgt : 1 < 2 ^ k + a := by
    have hpos : 0 < 2 ^ k := pow_pos (by decide) k
    omega
  have hlt : 2 ^ k + a < 2 ^ (d * k) + a ^ d := by
    have hdk : k ≤ d * k := Nat.le_mul_of_pos_left k (by omega)
    have hpow : 2 ^ k ≤ 2 ^ (d * k) := Nat.pow_le_pow_right (by decide) hdk
    have ha_lt : a < a ^ d := by
      simpa using Nat.pow_lt_pow_right ha hd
    exact Nat.add_lt_add_of_le_of_lt hpow ha_lt
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · omega
  · omega
