import OMAReductions.R_OeisA218656_conjecture_3_R1_H2_R1

-- Step OeisA218656.conjecture_3.R1.H2.R1.H2: hypothesis H2 of reduction OeisA218656.conjecture_3.R1.H2.R1
-- Credit: @markgoho
-- H2 := ∀ n x : ℕ, 1 ≤ x → x ≤ n →     (Nat.Prime (x^8+(2*n+1-x)^8) ↔       (2*n+1)^4 < Nat.minFac (x^8+(2*n+1-x)^8))

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R1_H2_R1.H2 := by
  exact OMA.R_OeisA218656_conjecture_3_R1_H2_R1.bridge_from_parent
