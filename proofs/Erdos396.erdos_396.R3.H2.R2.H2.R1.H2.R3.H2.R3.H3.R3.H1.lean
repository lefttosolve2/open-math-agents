import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R3.H3.R3
-- Credit: @theopavlove
-- H1 := ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro p n j hp hj hle
  have h1p : 1 < p := hp.one_lt
  have hmod : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have h2 : p ^ j ≤ 2 * n := hle.trans (Nat.mul_le_mul_left 2 hmod)
  have hp1 : p ^ 1 ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  rw [Nat.pow_one] at hp1
  have hge : 2 ≤ p ^ j := hp.two_le.trans hp1
  have hn0 : 2 * n ≠ 0 := by omega
  refine Nat.le_of_not_lt fun h => ?_
  have hlt : 2 * n < p ^ j := (Nat.log_lt_iff_lt_pow h1p hn0).mp h
  omega
