import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ p n : ℕ, p.Prime → (Nat.centralBinom n).factorization p ≤     ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1.H1
  intro p n hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hf := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := Nat.log p (n + n) + 1) hp
    (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hf, Finset.card_filter]
  rw [show Finset.Ico 1 (Nat.log p (n + n) + 1) = Finset.Icc 1 (Nat.log p (n + n)) by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  apply Finset.sum_le_sum
  intro j hj
  split_ifs with h
  · have hq : 0 < p ^ j := pow_pos hp.pos j
    have h1 := Nat.div_add_mod n (p ^ j)
    have h2 := Nat.mod_lt n hq
    have : 2 * (n / p ^ j) + 1 ≤ (n + n) / p ^ j := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      nlinarith
    omega
  · exact Nat.zero_le _
