import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro n p i hmod
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hdm := Nat.div_add_mod n p
    have hEq : n - i = p * (n / p) := by omega
    rw [hEq, Nat.mul_div_cancel_left _ hp]
