import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3.H1 := by
  intro p n hp
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd := pow_pos hp.pos j
  have hm := Nat.mod_lt n hd
  suffices h : 2 * n / p ^ j < 2 * (n / p ^ j) +
      (if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0) + 1 by omega
  apply (Nat.div_lt_iff_lt_mul hd).2
  split_ifs <;> nlinarith [Nat.div_add_mod n (p ^ j)]
