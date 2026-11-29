import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R1.H1 := by
  intro p n j hp _ hle
  apply Nat.le_log_of_pow_le hp.one_lt
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.zero_mod, mul_zero] at hle
    have h1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
    omega
  · exact hle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
