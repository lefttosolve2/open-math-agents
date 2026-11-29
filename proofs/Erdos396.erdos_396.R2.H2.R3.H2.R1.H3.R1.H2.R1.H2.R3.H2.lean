import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R3.H2 := by
  intro n p i hi
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · subst hi
    have h : n - n % p = p * (n / p) := by have := Nat.div_add_mod n p; omega
    rw [h, Nat.mul_div_cancel_left (n / p) hp]
