import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp
  set d := p ^ j
  have hpos : 0 < d := pow_pos hp j
  have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hlt : n % d < d := Nat.mod_lt n hpos
  split_ifs with h
  · have h1 : 2 * n = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by
      have : 2 * (d * (n / d) + n % d) = 2 * n := by rw [hdm]
      have hd : d * (2 * (n / d) + 1) = 2 * (d * (n / d)) + d := by ring
      omega
    have hrem : (2 * (n % d) - d) / d = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (2 * n) / d = 2 * (n / d) + 1 := by
      rw [h1, Nat.mul_add_div hpos, hrem, add_zero]
    omega
  · have h1 : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
      have : 2 * (d * (n / d) + n % d) = 2 * n := by rw [hdm]
      have hd : d * (2 * (n / d)) = 2 * (d * (n / d)) := by ring
      omega
    have hrem : (2 * (n % d)) / d = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (2 * n) / d = 2 * (n / d) := by
      rw [h1, Nat.mul_add_div hpos, hrem, add_zero]
    omega
