import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H2 := by
  intro n p i _ hd hle
  obtain ⟨q, hq⟩ := hd
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  rw [hq, Nat.mul_div_cancel_left q hp] at hle
  have h1 : p * p ≤ p * (2 * q) := Nat.mul_le_mul_left p hle
  have h2 : p * q ≤ n := hq ▸ Nat.sub_le n i
  nlinarith
