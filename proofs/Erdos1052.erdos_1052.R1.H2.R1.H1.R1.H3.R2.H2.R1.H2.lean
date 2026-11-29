import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H2
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro p hp h5
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3 : p % 3 ≠ 0 := fun h => by
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (by omega)); omega
  refine ⟨by omega, fun h => by omega, fun h => by omega⟩
