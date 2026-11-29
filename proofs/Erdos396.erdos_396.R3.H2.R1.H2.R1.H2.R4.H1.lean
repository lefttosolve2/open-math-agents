import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H1
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have h1 := Nat.div_add_mod n (p ^ j)
  have h2 := Nat.mod_lt n hq
  have h3 : 2 * n / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
    conv_lhs => rw [← h1]
    rw [show 2 * (p ^ j * (n / p ^ j) + n % p ^ j) = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by ring,
      Nat.add_mul_div_left _ _ hq]
    ring
  rw [h3, Nat.add_sub_cancel_left]
  split_ifs with h
  · symm; exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · symm; exact Nat.div_eq_of_lt (by omega)
