import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R2.H2.R1.H2.R1
-- Credit: @tomo3141592653
-- H1 := ∀ p n : ℕ, p.Prime →     ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤       (Nat.centralBinom n).factorization p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro p n hp
  have h := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := Nat.log p (2 * n) + 1) hp
    (by rw [← two_mul]; exact Nat.lt_succ_self _)
  have hc : Nat.centralBinom n = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc, h]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
  omega
