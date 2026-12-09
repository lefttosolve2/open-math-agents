import OMAReductions.R_Erdos10_erdos_10_R1_H2_R2

/-!
Step Erdos10.erdos_10.R1.H2.R2.H1. Take `N = 1001`: no `n` satisfies both `1001 ≤ n` and `n ≤ 1000`,
so the statement holds vacuously.
-/

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1_H2_R2.H1 := by
  refine ⟨1001, fun n h1 h2 _ => ?_⟩
  exfalso
  omega
