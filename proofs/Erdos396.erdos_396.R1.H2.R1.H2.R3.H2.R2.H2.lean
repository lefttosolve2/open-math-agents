import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2
-- Credit: @mfmiami

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  have hm : 0 < p ^ j := pow_pos hp.pos j
  have hmod : n % p ^ j < p ^ j := Nat.mod_lt n hm
  have hdiv : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  have hle : (2 * n) / p ^ j * p ^ j ≤ 2 * n := Nat.div_mul_le_self (2 * n) (p ^ j)
  split_ifs with h
  · have hq : (2 * n) / p ^ j < 2 * (n / p ^ j) + 2 := by nlinarith
    omega
  · have hq : (2 * n) / p ^ j ≤ 2 * (n / p ^ j) := by nlinarith
    omega
