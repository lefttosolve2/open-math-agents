import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2_H2_R3.H2 := by
  intro P e
  rw [Finset.card_eq_sum_ones, Nat.factorization_prod (fun p _ => by positivity),
    Finsupp.finsetSum_apply]
  refine (Finset.sum_le_sum fun p hp => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  obtain ⟨-, hp3, k, hk⟩ := Finset.mem_filter.mp hp
  have h : 3 ∣ 1 + p ^ (2 * k + 1) := by
    have h2 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp3]
    have h1 : p ^ (2 * k) % 3 = 1 := by rw [pow_mul, Nat.pow_mod, h2, one_pow]; norm_num
    rw [Nat.dvd_iff_mod_eq_zero, pow_succ, Nat.add_mod, Nat.mul_mod, h1, hp3]
  rw [hk]
  exact Nat.prime_three.factorization_pos_of_dvd (by positivity) h
