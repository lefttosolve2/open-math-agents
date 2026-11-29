import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1
import Mathlib


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro p e hp hp2
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := e)
    omega
  · rw [add_comm]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
