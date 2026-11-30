import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1

/-! A carry when doubling forces divisibility of the central binomial coefficient. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R1.H2 := by
  rintro n p hp ⟨j, hcarry⟩
  have hj : 1 ≤ j := by
    cases j with
    | zero => simp [Nat.mod_one] at hcarry
    | succ k => omega
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),
    Nat.centralBinom_eq_two_mul_choose, two_mul]
  let bound := max (Nat.log p (n + n)) j + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (n + n) < bound by omega)]
  apply Finset.card_pos.mpr
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩
