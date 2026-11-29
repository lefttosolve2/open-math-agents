import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R3.H2.R1
-- Credit: @josusanmartin
-- A base-p digit at position j - 1 that is at least p / 2 forces a carry at position j.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro n p _ _
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj.1).1
  have hd := hj.2
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hd
  have h3 := Nat.mul_le_mul_left (p ^ r) hd
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [h3, Nat.zero_le (n % p ^ r)]
