import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p q j hp hcarry
  have hj : 1 ≤ j := by
    cases j with
    | zero => simp [Nat.mod_one] at hcarry
    | succ j => omega
  let b := max j (Nat.log p (q + q)) + 1
  have hlog : Nat.log p (q + q) < b := Nat.lt_succ_of_le (le_max_right _ _)
  have hjb : j < b := Nat.lt_succ_of_le (le_max_left _ _)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hlog]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hj, hjb⟩, by simpa [two_mul] using hcarry⟩⟩
