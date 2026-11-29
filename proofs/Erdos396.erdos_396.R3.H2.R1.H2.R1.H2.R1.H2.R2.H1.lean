import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R2
-- Credit: @josusanmartin
-- Writing n = q * (n / q) + r with r < q = p ^ j gives 2 * n < (2 * (n / q) + 2) * q.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hmod : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have h1 : 2 * n < (2 * (n / p ^ j) + 2) * p ^ j := by nlinarith [hdm, hmod]
  have h2 : 2 * n / p ^ j < 2 * (n / p ^ j) + 2 := (Nat.div_lt_iff_lt_mul hq).mpr h1
  omega
