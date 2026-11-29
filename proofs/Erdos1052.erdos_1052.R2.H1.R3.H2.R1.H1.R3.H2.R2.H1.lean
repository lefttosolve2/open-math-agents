import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R2
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p) →     (∑ p ∈ s, (1 / ((p : ℚ) + 1))) ≤ (∑ p ∈ s, (1 / (p : ℚ))) ∧     (∑ p ∈ s, (1 / (p : ℚ))) ≤ 2 * (∑ p ∈ s, (1 / ((p : ℚ) + 1)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R2.H1
  intro s hs
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    have : (0 : ℚ) < p := by exact_mod_cast hs p hp
    apply one_div_le_one_div_of_le this; linarith
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have h1 : (1 : ℚ) ≤ p := by exact_mod_cast hs p hp
    rw [div_le_iff₀ (by linarith), mul_comm]
    field_simp
    linarith
