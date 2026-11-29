import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R3.H3.R1.H1
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1 := by
  intro n p i hmod hle
  refine ⟨0, ?_⟩
  simpa [hmod] using hle
