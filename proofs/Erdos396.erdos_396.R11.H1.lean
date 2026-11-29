import OMAReductions.R_Erdos396_erdos_396_R11

-- Step Erdos396.erdos_396.R11.H1
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11.H1 := by
  intro n p b hp hb
  have hp1 := hp.one_lt
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hlog : Nat.log p (n + n) < b := Nat.log_lt_of_lt_pow (by omega) (by rw [← two_mul]; exact hb)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨hjb, hodd⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨hjb, ?_⟩
  have hq : 0 < p ^ j := pow_pos hp.pos j
  set q := n / p ^ j
  set r := n % p ^ j
  have hn : n = p ^ j * q + r := (Nat.div_add_mod n (p ^ j)).symm
  have hr : r < p ^ j := Nat.mod_lt n hq
  have h2 : (n + n) / p ^ j = 2 * q + (2 * r) / p ^ j := by
    rw [hn, show p ^ j * q + r + (p ^ j * q + r) = 2 * r + p ^ j * (2 * q) by ring, Nat.add_mul_div_left _ _ hq]
    ring
  rw [h2] at hodd
  by_contra hlt
  push Not at hlt
  have : (2 * r) / p ^ j = 0 := Nat.div_eq_of_lt (by omega)
  rw [this, add_zero] at hodd
  exact (Nat.not_odd_iff_even.2 (even_two_mul q)) hodd
