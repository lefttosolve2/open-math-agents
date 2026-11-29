import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R1
-- Credit: @al3j4ndr079
-- H1 := ∀ p m : ℕ, p.Prime → m.centralBinom.factorization p ≤ ((Finset.Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card
--
-- Proof: Kummer (Nat.factorization_choose') counts exactly the positions j in Ico 1 (log p (2m) + 1) = Icc 1 (log p (2m))
-- with p ^ j ≤ m % p ^ j + m % p ^ j, which is the filtered set on the right.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1.H1 := by
  intro p m hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul m,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (m + m)))]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hj ⊢
  exact ⟨⟨hj.1.1, by omega⟩, by rw [two_mul]; exact hj.2⟩
