import OMAReductions.R_mo_509986_R1

theorem OMA.solution : OMA.R_mo_509986_R1.H1 := by
  refine ⟨4, fun k hk => ?_⟩
  set P := Nat.primeCounting (2 * k) with hP
  have hc : P = ((Finset.range (2 * k + 1)).filter Nat.Prime).card := by
    rw [hP, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hb : k.centralBinom ≤ (2 * k) ^ P := by
    conv_lhs => rw [← Nat.prod_pow_factorization_centralBinom k]
    rw [hc, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_le_prod' (fun p _ => ?_)
    split
    · rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.pow_factorization_choose_le (by omega)
    · rename_i h
      rw [Nat.factorization_eq_zero_of_not_prime _ h, pow_zero]
  have hpos : 1 ≤ P := by
    rw [hc]
    refine Finset.card_pos.2 ⟨2, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two⟩
  have h4 := Nat.four_pow_lt_mul_centralBinom k hk
  set L := Nat.log 2 k with hL
  have hk2 : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) k
  have h2k : 2 * k ≤ 2 ^ (L + 2) := by
    rw [pow_succ]
    omega
  have : 2 ^ (2 * k) < 2 ^ (L + 1 + (L + 2) * P) := by
    calc 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    _ < k * k.centralBinom := h4
    _ ≤ 2 ^ (L + 1) * (2 ^ (L + 2)) ^ P :=
        Nat.mul_le_mul hk2.le (hb.trans (Nat.pow_le_pow_left h2k P))
    _ = 2 ^ (L + 1 + (L + 2) * P) := by rw [← pow_mul, ← pow_add]
  have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
  by_contra hcon
  have h6 : (L + 1) * P < k := by omega
  have h7 : L * 1 ≤ L * P := Nat.mul_le_mul_left L hpos
  rw [add_mul, one_mul] at h6
  rw [add_mul] at h5
  omega
