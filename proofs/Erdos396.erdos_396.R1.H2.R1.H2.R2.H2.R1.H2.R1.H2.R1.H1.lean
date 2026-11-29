import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p hp hpx
  obtain ⟨q, rfl⟩ := hpx
  rw [Nat.mul_div_cancel_left q hp]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith
