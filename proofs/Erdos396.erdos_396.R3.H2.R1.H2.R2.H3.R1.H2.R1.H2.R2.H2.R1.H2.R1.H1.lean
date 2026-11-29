import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R2.H2.R1.H2.R1
-- Credit: @josusanmartin
-- H1 := ∀ p n : ℕ, p.Prime →     ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤       (Nat.centralBinom n).factorization p

-- Kummer's theorem for the central binomial coefficient: the carries of n + n in base p.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro p n hp
  haveI : Fact p.Prime := ⟨hp⟩
  have e : n + n = 2 * n := by ring
  have key := padicValNat_choose' (p := p) (n := n) (k := n) (b := Nat.log p (2 * n) + 1)
    (by rw [e]; exact Nat.lt_succ_self _)
  rw [e] at key
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, key]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hj
  exact ⟨⟨h1, by omega⟩, by omega⟩
