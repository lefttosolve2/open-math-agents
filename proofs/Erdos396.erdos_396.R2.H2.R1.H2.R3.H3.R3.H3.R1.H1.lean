import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R1.H1 := by
  intro n p i hip hin hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hn : n = p * k + i := by
    calc
      n = (n - i) + i := by omega
      _ = p * k + i := by rw [hk]
  calc
    n % p = (p * k + i) % p := by rw [hn]
    _ = (p * k % p + i % p) % p := by rw [Nat.add_mod]
    _ = (0 + i % p) % p := by
      rw [Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
    _ = i % p := by rw [Nat.zero_add, Nat.mod_mod]
    _ = i := Nat.mod_eq_of_lt hip
