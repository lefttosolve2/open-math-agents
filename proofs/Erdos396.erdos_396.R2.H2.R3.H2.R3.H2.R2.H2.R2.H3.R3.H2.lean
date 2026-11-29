import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R2_H3_R3.H2 := by
  intro c p j hp hlt
  have hq : 0 < p ^ j := pow_pos hp j
  have h2c : 2 * c = p ^ j * (2 * (c / p ^ j)) + 2 * (c % p ^ j) := by
    calc 2 * c = 2 * (p ^ j * (c / p ^ j) + c % p ^ j) := by rw [Nat.div_add_mod]
      _ = p ^ j * (2 * (c / p ^ j)) + 2 * (c % p ^ j) := by ring
  have hdiv : (2 * c) / p ^ j = 2 * (c / p ^ j) + (2 * (c % p ^ j)) / p ^ j := by
    rw [h2c, Nat.mul_add_div hq]
  by_contra hnot
  have h0 : (2 * (c % p ^ j)) / p ^ j = 0 := Nat.div_eq_of_lt (by omega)
  omega
