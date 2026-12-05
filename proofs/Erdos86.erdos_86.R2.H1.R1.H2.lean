import OMAReductions.R_Erdos86_erdos_86_R2_H1_R1

-- Step Erdos86.erdos_86.R2.H1.R1.H2: hypothesis H2 of reduction Erdos86.erdos_86.R2.H1.R1
-- Credit: @Asynonymous
-- H2 := ∀ n : ℕ, 10000 ≤ n → ∀ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n →     (63 / 100 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) →     cycleGraph 4 ⊑ H

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R2_H1_R1.H2 :=
  OMA.R_Erdos86_erdos_86_R2_H1_R1.density_bridge

