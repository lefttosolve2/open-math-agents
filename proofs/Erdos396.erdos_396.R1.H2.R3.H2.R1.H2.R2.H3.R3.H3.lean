import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R2.H3.R3
-- Credit: @ultimatechris
-- H3 := ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

namespace OMA.P_Erdos396_logle

-- A remainder that is at least half of a prime power bounds the exponent by the binary logarithm.
lemma le_log_of_pow_le (n p j : ℕ) (hp : p.Prime) (hn : 1 ≤ n)
    (h : p ^ j ≤ 2 * (n % p ^ j)) : j ≤ Nat.log p (2 * n) := by
  have hb : 1 < p := hp.one_lt
  have hy : 2 * n ≠ 0 := by omega
  rw [Nat.le_log_iff_pow_le hb hy]
  have h1 : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  omega

end OMA.P_Erdos396_logle

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R3.H3 := by
  intro n p j hp hn h
  exact OMA.P_Erdos396_logle.le_log_of_pow_le n p j hp hn h

