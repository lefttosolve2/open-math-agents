import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H2 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(![0, c] : ℝ²), ![1, 0], ?_⟩
  intro p hp
  refine ⟨p 0, ?_⟩
  rw [vadd_eq_add]
  ext i
  fin_cases i <;> simp [hS p hp]
