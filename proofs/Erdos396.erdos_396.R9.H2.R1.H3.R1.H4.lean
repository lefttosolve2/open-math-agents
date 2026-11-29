import OMAReductions.R_Erdos396_erdos_396_R9_H2_R1_H3_R1

/-! Kummer’s carry count for the central binomial coefficient. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R1_H3_R1.H4 := by
  intro n p hp _
  simp only [Nat.centralBinom, two_mul]
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  apply congrArg Finset.card
  ext j
  cases j with
  | zero => simp [Nat.mod_one]
  | succ j => simp [Finset.mem_Ico]
