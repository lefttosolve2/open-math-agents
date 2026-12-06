import OMAReductions.R_mse_3219050_R1_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R2.H1 := by
  intro n a d ha hd hodd ⟨m, hm⟩ hp
  have hdv : 2 ^ m + a ∣ 2 ^ n + a ^ d := by
    have := Odd.nat_add_dvd_pow_add_pow (2 ^ m) a hodd
    rwa [← pow_mul, mul_comm, ← hm] at this
  have h3 : 3 ≤ d := by obtain ⟨k, hk⟩ := hodd; omega
  have hlt : 2 ^ m + a < 2 ^ n + a ^ d := by
    have h1 : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by rw [hm]; exact Nat.le_mul_of_pos_left m (by omega))
    have h2 : a < a ^ d := by
      calc a = a ^ 1 := (pow_one a).symm
        _ < a ^ d := Nat.pow_lt_pow_right ha hd
    omega
  rcases (Nat.dvd_prime hp).mp hdv with h | h
  · have : 0 < 2 ^ m := by positivity
    omega
  · omega
