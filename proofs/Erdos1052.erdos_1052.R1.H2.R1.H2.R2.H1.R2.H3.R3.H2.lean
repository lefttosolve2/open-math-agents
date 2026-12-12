import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H1_R2_H3_R3.H2 := by
  intro P e
  have key : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, pow_add, Nat.mul_mod, ih]
      norm_num
  rw [Nat.factorization_prod (fun x _ => by omega), Finsupp.finsetSum_apply, Finset.card_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · obtain ⟨h3, k, hk⟩ := h
    refine (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).1 ?_
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, show x ^ e x % 3 = 2 by rw [hk, Nat.pow_mod, h3, key]]
  · exact Nat.zero_le _
