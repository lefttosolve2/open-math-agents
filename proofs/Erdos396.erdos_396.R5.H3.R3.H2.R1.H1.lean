import OMAReductions.R_Erdos396_erdos_396_R5_H3_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R3_H2_R1.H1 := by
  intro p n j hp h
  have hj : 1 ≤ j := by
    cases j with
    | zero => simp [Nat.mod_one] at h
    | succ j => omega
  have hle : p ^ j ≤ n + n := by
    have := Nat.mod_le n (p ^ j); omega
  have hjlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hfac := @Nat.factorization_choose' p n n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, by omega⟩
  have hpos : 0 < (Nat.choose (n + n) n).factorization p := by
    rw [hfac]; exact Finset.card_pos.mpr ⟨j, hmem⟩
  have hcb : n.centralBinom = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb]
  exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)
