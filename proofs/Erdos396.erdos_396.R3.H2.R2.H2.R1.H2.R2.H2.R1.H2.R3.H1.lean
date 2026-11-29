import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R3.H1
-- Credit: @Kaarssteun

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro p n hp
  have h := Nat.factorization_choose (p := p) (n := 2 * n) (k := n) (b := Nat.log p (2 * n) + 1) hp
    (by omega) (Nat.lt_succ_self _)
  have e : 2 * n - n = n := by omega
  rw [e] at h
  rw [Nat.centralBinom_eq_two_mul_choose, h]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
  omega
