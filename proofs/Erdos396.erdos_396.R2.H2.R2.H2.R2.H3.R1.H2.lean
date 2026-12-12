import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H3_R1

/- A digit j-1 of n at least p/2 gives p^j ≤ 2(n mod p^j) ≤ 2n, so j ≤ log_p(2n): the first filter is a subset of the second. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H3_R1.H2 := by
  have carry : ∀ n p r : ℕ, p ≤ 2 * ((n / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    intro n p r h
    rw [Nat.mod_pow_succ, pow_succ]
    nlinarith [Nat.zero_le (n % p ^ r), Nat.zero_le (p ^ r)]
  intro n p hp hn
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hj.1.1, ?_⟩, hj.2⟩
  have h1 := carry n p (j - 1) hj.2
  rw [show j - 1 + 1 = j by omega] at h1
  exact Nat.le_log_of_pow_le hp.one_lt (h1.trans (by have := Nat.mod_le n (p ^ j); omega))
