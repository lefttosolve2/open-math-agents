import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R2

-- Step Erdos1152.erdos_1152.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1152.erdos_1152.R1.H2.R2
-- Credit: @markgoho
-- H1 := ∀ (s : Finset ℝ) (k : ℕ) (g : ℝ[X]), g.natDegree ≤ s.card + k →     (∀ x ∈ s, g.eval x = 0) →     ∀ a b : Fin (k+1) → ℝ, (∀ i, a i < b i) →       (∀ i j, i < j → b i ≤ a j) →       let v (x : ℝ) := g.eval x * ∏ y ∈ s, (x - y)       ¬ ∀ i, v (a i) * v (b i) < 0

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1_H2_R2.H1 := by
  exact OMA.R_Erdos1152_erdos_1152_R1_H2_R2.finite_alternation_obstruction
