import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1

-- Credit: @webtrading111

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1.H3 := by
  intro n hn
  by_contra h
  have hlt : n < 6 := Nat.lt_of_not_le h
  interval_cases n <;> simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn <;> revert hn <;> decide
