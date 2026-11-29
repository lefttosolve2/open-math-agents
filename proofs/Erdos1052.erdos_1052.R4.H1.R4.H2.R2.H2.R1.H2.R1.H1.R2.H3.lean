import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H2_R1_H1_R2.H3 := by
  intro S f a B hpos hdvd hbound
  have hn := Finset.prod_ne_zero_iff.mpr (fun p hp => (hpos p hp).ne')
  have h := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp hdvd
  rw [Nat.factorization_prod_apply (fun p hp => (hpos p hp).ne')] at h
  apply h.trans
  calc
    _ = ∑ p ∈ S.filter (fun p => 3 ∣ f p), (f p).factorization 3 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hd : 3 ∣ f p <;> simp [hd, Nat.factorization_eq_zero_of_not_dvd]
    _ ≤ ∑ _p ∈ S.filter (fun p => 3 ∣ f p), B :=
      Finset.sum_le_sum fun p hp => hbound p (Finset.mem_filter.mp hp).1
    _ = _ := by simp
