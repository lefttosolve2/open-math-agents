import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R3.H3
-- Credit: @drdedge

/-!
If `p` is prime and `p ^ j ≤ 2 * (n % p ^ j)`, then `n % p ^ j ≤ n` gives `p ^ j ≤ 2 * n`,
hence `j ≤ Nat.log p (2 * n)`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R3.H3 := by
  intro n p j hp _ h
  exact Nat.le_log_of_pow_le hp.one_lt
    (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
