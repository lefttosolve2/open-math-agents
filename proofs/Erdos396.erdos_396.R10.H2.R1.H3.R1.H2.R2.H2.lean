import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1_H2_R2.H2 := by
  intro m i p hp hd hi
  rw [Nat.centralBinom, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (m + m)))]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj, hc⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj1, hjlog⟩ := Finset.mem_Ico.mp hj
  have hj2 : 2 ≤ j := by
    by_contra! hj'
    obtain rfl : j = 1 := by omega
    simp [Nat.mod_eq_zero_of_dvd hd, hp.ne_zero] at hc
  have hdj : p ∣ p ^ j := dvd_pow_self p (by omega)
  have hlt := Nat.mod_lt m (pow_pos hp.pos j)
  have hgap := Nat.le_of_dvd (by omega : 0 < p ^ j - m % p ^ j)
    (Nat.dvd_sub hdj ((Nat.dvd_mod_iff hdj).mpr hd))
  have hshift : m % p ^ j + i < p ^ j := by omega
  have himod : i % p ^ j = i := Nat.mod_eq_of_lt (by omega)
  have hmod : (m + i) % p ^ j = m % p ^ j + i := by
    rw [Nat.add_mod, himod, Nat.mod_eq_of_lt hshift]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hj2, ?_⟩, by rw [hmod]; omega⟩
  have hlog := Nat.log_le_self p (m + m)
  omega
