import OMAReductions.R_Erdos1003_erdos_1003_R2

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H1 := by
  unfold OMA.R_Erdos1003_erdos_1003_R2.H1
  refine ⟨1, ?_⟩
  rw [Nat.totient_one, Nat.totient_two]
