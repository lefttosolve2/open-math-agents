import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H2.R3.H1
-- Credit: @qwe75983
--
-- Same statement as the `07ef924847ab` cluster: `2 ^ padicValNat 2 n ∣ n` (`pow_padicValNat_dvd`)
-- and `2 ^ padicValNat 2 n ≤ n` (`Nat.le_of_dvd`, using `0 < n`).

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R3.H1 := by
  intro n hn
  exact ⟨pow_padicValNat_dvd, Nat.le_of_dvd hn pow_padicValNat_dvd⟩
