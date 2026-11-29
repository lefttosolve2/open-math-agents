import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3
-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H1
-- Credit: @dito94
-- Same statement as the merged step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H1; its proof is reused here with the namespace renamed.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H1 := by
  intro n p j hp hj hlt
  have hP : 0 < p ^ j := pow_pos hp.pos j
  have hsplit : 2 * n / p ^ j = 2 * (n / p ^ j) + 2 * (n % p ^ j) / p ^ j := by
    conv_lhs => rw [← Nat.div_add_mod n (p ^ j)]
    rw [show 2 * (p ^ j * (n / p ^ j) + n % p ^ j) = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by ring,
      Nat.add_mul_div_left _ _ hP]
    ring
  have hcarry : p ^ j ≤ n % p ^ j + n % p ^ j := by
    have h1 : 0 < 2 * (n % p ^ j) / p ^ j := by omega
    have := (Nat.div_pos_iff.1 h1).2
    omega
  have hle : p ^ j ≤ n + n := by
    have := Nat.mod_le n (p ^ j)
    omega
  have hjlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hfac : 0 < (Nat.choose (n + n) n).factorization p := by
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    apply Finset.card_pos.2
    exact ⟨j, by simp only [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hj, by omega⟩, hcarry⟩⟩
  have hc : n.centralBinom = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc]
  exact Nat.dvd_of_factorization_pos (by omega)
