import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp
  have hpos : 0 < p ^ j := pow_pos hp j
  have hdiv := Nat.div_add_mod n (p ^ j)
  have hrem := Nat.mod_lt n hpos
  have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by linarith [hdiv]
  split_ifs with h
  · have hq : (2 * n) / p ^ j = 2 * (n / p ^ j) + 1 := by
      have h2n' : 2 * n = (2 * (n % p ^ j) - p ^ j) + p ^ j * (2 * (n / p ^ j) + 1) := by
        have : p ^ j * (2 * (n / p ^ j) + 1) = p ^ j * (2 * (n / p ^ j)) + p ^ j := by ring
        omega
      rw [h2n', Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
    omega
  · have hq : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
      rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by omega,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
    omega
