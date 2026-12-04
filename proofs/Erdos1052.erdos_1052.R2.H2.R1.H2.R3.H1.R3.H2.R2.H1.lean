import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R3.H2.R2
-- Credit: @GuangyongFu
-- H1 := ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R3_H2_R2.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  simp [Nat.Coprime]

