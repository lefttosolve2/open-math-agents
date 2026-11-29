import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R1
-- Credit: @perturbedmuffin
-- H1 := ∀ n k p i : ℕ, k < n → i ≤ k → n < p → padicValNat p (n - i) = 0

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R1.H1 := by
  intro n k p i hkn hik hnp
  have hi : i < n := lt_of_le_of_lt hik hkn
  have hpos : 0 < n - i := Nat.sub_pos_of_lt hi
  have hlt : n - i < p := by omega
  apply padicValNat.eq_zero_of_not_dvd
  intro hd
  exact Nat.not_le_of_lt hlt (Nat.le_of_dvd hpos hd)

