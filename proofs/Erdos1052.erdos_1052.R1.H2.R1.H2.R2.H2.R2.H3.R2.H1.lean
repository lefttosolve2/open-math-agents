import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H3.R2.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R2.H1 := by
  intro p e
  have h : Nat.Coprime (p ^ e) (p ^ e + 1) :=
    (Nat.coprime_self_add_right).2 (Nat.coprime_one_right _)
  rw [add_comm] at h
  exact h.symm
