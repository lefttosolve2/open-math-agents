import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ n k p : ℕ, k < n → n < p → ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H2
  intro n k p hk hp
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega
