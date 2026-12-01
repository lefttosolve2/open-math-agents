import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro x p hpx hle
  obtain ⟨q, rfl⟩ := hpx
  by_cases hp : p = 0
  · subst hp; simp
  · rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hp)] at hle
    have h1 := Nat.mul_le_mul_left p hle
    nlinarith
