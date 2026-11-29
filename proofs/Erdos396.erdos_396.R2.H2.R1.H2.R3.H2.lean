import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  set q := p ^ j
  have hq : 0 < q := pow_pos hp.pos j
  have hdiv : q * (n / q) + n % q = n := Nat.div_add_mod n q
  have hmod : n % q < q := Nat.mod_lt n hq
  split_ifs with h
  · have hlt : 2 * n < q * (2 * (n / q) + 2) := by
      have : q * (2 * (n / q) + 2) = 2 * (q * (n / q)) + 2 * q := by ring
      omega
    have hqlt : (2 * n) / q < 2 * (n / q) + 2 := Nat.div_lt_of_lt_mul hlt
    omega
  · have hlt : 2 * n < q * (2 * (n / q) + 1) := by
      have : q * (2 * (n / q) + 1) = 2 * (q * (n / q)) + q := by ring
      omega
    have hqlt : (2 * n) / q < 2 * (n / q) + 1 := Nat.div_lt_of_lt_mul hlt
    omega
