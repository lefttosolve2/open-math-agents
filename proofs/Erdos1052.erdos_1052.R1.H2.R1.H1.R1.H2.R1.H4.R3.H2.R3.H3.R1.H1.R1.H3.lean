import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1.H3 := by
  intro n hn
  by_contra hlt
  have hlt6 : n < 6 := by omega
  have h05 : ∀ k : Fin 6, ¬ Erdos1052.IsUnitaryPerfect k.val := by
    unfold Erdos1052.IsUnitaryPerfect Erdos1052.properUnitaryDivisors
    decide
  exact h05 ⟨n, hlt6⟩ hn
