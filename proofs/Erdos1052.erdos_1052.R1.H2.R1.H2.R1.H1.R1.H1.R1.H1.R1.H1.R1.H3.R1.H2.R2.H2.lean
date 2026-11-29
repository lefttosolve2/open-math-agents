import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R2.H2
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2.H2 := by
  intro e he
  obtain ⟨t, rfl⟩ : ∃ t, e = 4 * (2 * t + 1) := ⟨e / 8, by omega⟩
  rw [pow_mul]
  have := Odd.nat_add_dvd_pow_add_pow (4365089 ^ 4) 1 (odd_two_mul_add_one t)
  rwa [one_pow] at this
