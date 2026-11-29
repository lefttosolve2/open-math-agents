import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R1.H2
-- Credit: @drdedge

/-!
When `k < n` and `n < p`, every factor `n - i` (`i ≤ k`) satisfies `0 < n - i < p`, so `¬ p ∣ n - i`
and `padicValNat p (n - i) = 0`, vanishing the window sum.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1.H2 := by
  intro n k p hkn hnp
  apply Finset.sum_eq_zero
  intro i hi
  have hi_le_k : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hni_pos : 0 < n - i := Nat.sub_pos_of_lt (lt_of_le_of_lt hi_le_k hkn)
  have hni_lt_p : n - i < p := lt_of_le_of_lt (Nat.sub_le n i) hnp
  have hnotdvd : ¬ p ∣ n - i := fun hdvd =>
    (not_le_of_gt hni_lt_p) (Nat.le_of_dvd hni_pos hdvd)
  exact padicValNat.eq_zero_of_not_dvd hnotdvd
