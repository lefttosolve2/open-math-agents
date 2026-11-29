import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @theopavlove
-- H1 := ∀ p n : ℕ, p.Prime →     ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤       (Nat.centralBinom n).factorization p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n hp
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.two_mul]
  have hb := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hicc : Finset.Ico 1 (Nat.log p (n + n) + 1) = Finset.Icc 1 (Nat.log p (n + n)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hicc] at hb
  simp only [Nat.two_mul]
  rw [hb]
