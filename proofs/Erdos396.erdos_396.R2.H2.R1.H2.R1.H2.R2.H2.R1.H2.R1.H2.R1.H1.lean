import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hmod hle
  refine ⟨0, ?_⟩
  simp only [Nat.pow_zero, Nat.div_one]
  rw [hmod]
  exact hle
