import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R2.H3 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0 : ∀ x ∈ s, 1 + x ^ e x ≠ 0 := fun x _ => by omega
    have hs : ∏ p ∈ s, (1 + p ^ e p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h0
    rw [Finset.prod_insert ha, Nat.factorization_mul (by omega) hs, Finsupp.add_apply,
      Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [ha])]
      have h3 : 3 ∣ 1 + a ^ e a := by
        obtain ⟨m, hm⟩ := h.2
        have : a ^ e a % 3 = 2 := by
          rw [hm, Nat.pow_mod, h.1, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
          norm_num
        omega
      have := Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3
      omega
    · omega
