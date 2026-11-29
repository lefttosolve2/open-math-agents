import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3
-- Credit: @pawvazelk-arch

private lemma term_le (n m : ℕ) (hm : 0 < m) :
    2 * n / m - 2 * (n / m) ≤ if m ≤ 2 * (n % m) then 1 else 0 := by
  have e : 2 * n = 2 * (n % m) + (2 * (n / m)) * m := by
    have := Nat.mod_add_div n m
    rw [mul_assoc, mul_comm (n / m) m]
    omega
  rw [e, Nat.add_mul_div_right _ _ hm]
  have hlt : n % m < m := Nat.mod_lt _ hm
  split_ifs with h
  · have : 2 * (n % m) / m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hm]; omega
    omega
  · rw [Nat.div_eq_of_lt (by omega)]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3.H2 := by
  intro p n hp
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  exact term_le n (p ^ j) (pow_pos hp.pos j)
