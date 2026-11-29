import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3
-- Credit: @ChristFollower873461
-- H1 := ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3.H1 := by
  intro n p j hp hj jump
  rw [two_mul, two_mul, Nat.add_div (pow_pos hp.pos j)] at jump
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < Nat.log p (n+n)+j+1 by omega)]
  exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj,by omega⟩,by split_ifs at jump <;> omega⟩⟩).ne'

