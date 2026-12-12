import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H3_R1

/- Digit j-1 of n at least p/2 forces p^j ≤ 2(n mod p^j), so the first filter is a subset of the second. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H3_R1.H1 := by
  have carry : ∀ n p r : ℕ, p ≤ 2 * ((n / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    intro n p r h
    rw [Nat.mod_pow_succ, pow_succ]
    nlinarith [Nat.zero_le (n % p ^ r), Nat.zero_le (p ^ r)]
  intro n p hp hn
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
  refine ⟨hj.1, ?_⟩
  have := carry n p (j - 1) hj.2
  rwa [show j - 1 + 1 = j by omega] at this
