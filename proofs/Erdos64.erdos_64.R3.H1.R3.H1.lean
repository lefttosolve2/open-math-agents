import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3

-- Step Erdos64.erdos_64.R3.H1.R3.H1: hypothesis H1 of reduction Erdos64.erdos_64.R3.H1.R3
-- Credit: @markgoho
-- H1 := ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],     3 ≤ G.minDegree →     (∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) →     ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R3.H1 := by
  exact OMA.R_Erdos64_erdos_64_R3_H1_R3.short_walks
