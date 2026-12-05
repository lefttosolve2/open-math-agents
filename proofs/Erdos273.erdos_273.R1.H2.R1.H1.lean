import OMAReductions.R_Erdos273_erdos_273_R1_H2_R1

-- Step Erdos273.erdos_273.R1.H2.R1.H1: hypothesis H1 of reduction Erdos273.erdos_273.R1.H2.R1
-- Credit: @markgoho
-- H1 := let C (s : Finset ℕ) := (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧     ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]   ∃ s t : Finset ℕ, C s ∧ C t ∧ (s ∩ t).card ≤ 8

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R1.H1 := by
  exact OMA.R_Erdos273_erdos_273_R1_H2_R1.initial_pair
