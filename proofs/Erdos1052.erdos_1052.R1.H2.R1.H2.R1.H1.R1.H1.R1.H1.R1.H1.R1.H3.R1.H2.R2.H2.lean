import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R2
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ e : ℕ, e % 8 = 4 → 4365089 ^ 4 + 1 ∣ 4365089 ^ e + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2.H2
  intro e he
  obtain ⟨t, rfl⟩ : ∃ t, e = 4 * (2 * t + 1) := ⟨e / 8, by omega⟩
  rw [pow_mul]
  exact Odd.nat_add_dvd_pow_add_pow _ 1 (odd_two_mul_add_one t) |>.trans (by simp)
