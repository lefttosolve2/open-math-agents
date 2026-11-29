import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R1
-- Credit: @al3j4ndr079
-- H1 := ∀ p n : ℕ, p.Prime → (Nat.centralBinom n).factorization p ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))
--
-- Proof: by Kummer the valuation is a sum over j of [p ^ j ≤ n % p ^ j + n % p ^ j], and by Nat.add_div
-- (n + n) / p ^ j - 2 * (n / p ^ j) is exactly that indicator, termwise.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1.H1 := by
  intro p n hp
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul n,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n))), Finset.card_filter]
  have hIco : Finset.Ico 1 (Nat.log p (n + n) + 1) = Finset.Icc 1 (Nat.log p (n + n)) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco]
  apply Finset.sum_le_sum
  intro j _
  have hP : 0 < p ^ j := pow_pos hp.pos j
  rw [Nat.add_div hP]
  generalize p ^ j = P at *
  generalize n / P = x
  split_ifs <;> omega
