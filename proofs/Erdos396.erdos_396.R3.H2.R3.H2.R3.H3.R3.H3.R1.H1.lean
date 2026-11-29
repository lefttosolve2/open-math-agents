import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R1
-- Credit: @zanperko (Žan Perko)
-- Doubling n produces a carry out of the j lowest base-p digits exactly when p ^ j ≤ 2 * (n % p ^ j).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R1.H1 := by
  intro p n j hp
  have hq : 0 < p ^ j := Nat.pow_pos hp
  generalize p ^ j = q at hq
  have hb : n % q < q := Nat.mod_lt _ hq
  have hn : q * (n / q) + n % q = n := Nat.div_add_mod n q
  have h2 : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by
    have : q * (2 * (n / q)) = 2 * (q * (n / q)) := Nat.mul_left_comm _ _ _
    omega
  have h3 : (2 * n) / q = 2 * (n % q) / q + 2 * (n / q) := by
    rw [h2, Nat.add_mul_div_left _ _ hq]
  rw [h3, Nat.add_sub_cancel]
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)
