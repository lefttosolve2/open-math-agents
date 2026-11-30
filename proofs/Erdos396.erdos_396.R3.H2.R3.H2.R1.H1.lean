import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H1 (shorter proof; first solve: @weed1231)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H1 := by
  intro p n hp
  have := Nat.log_le_self p (n + n)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp (by omega : _ < n + n + 1),
    Finset.card_filter]
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · have := Nat.div_add_mod n (p ^ j)
    have := (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2
      (by nlinarith : (2 * (n / p ^ j) + 1) * p ^ j ≤ n + n)
    omega
  · omega
