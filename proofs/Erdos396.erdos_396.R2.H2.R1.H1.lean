import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1

-- Shorter proof (the first solve keeps its credit).
-- A base-p digit d of n at position r with p <= 2d gives a carry at level r + 1, so Kummer's count for C(2n, n) is positive.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1.H1 := by
  intro n p r hp h
  have hP : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    have := Nat.mul_le_mul_left (p ^ r) h
    rw [Nat.mod_pow_succ, pow_succ]
    nlinarith [Nat.zero_le (n % p ^ r)]
  refine Nat.dvd_of_factorization_pos ?_
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
  refine (Finset.card_pos.2 ⟨r + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt ?_)⟩, ?_⟩⟩).ne'
  · have := Nat.mod_le n (p ^ (r + 1))
    omega
  rw [two_mul, Nat.add_sub_cancel]
  omega
