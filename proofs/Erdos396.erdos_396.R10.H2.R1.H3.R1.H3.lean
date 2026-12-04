import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1_H3_R1.H3 := by
  intro k n p hkn _ hkp hnonzero
  have hpos (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : n - j ≠ 0 := by
    have := Finset.mem_range.mp hj
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply hpos] at hnonzero ⊢
  obtain ⟨i, hi, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnonzero
  have hd : p ∣ n - i := by
    by_contra h
    exact hval (Nat.factorization_eq_zero_of_not_dvd h)
  have hik := Finset.mem_range.mp hi
  refine ⟨i, by omega, hd, Finset.sum_eq_single_of_mem i hi ?_⟩
  intro j hj hji
  have hjk := Finset.mem_range.mp hj
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdj
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · have := Nat.le_of_dvd (by omega : 0 < (n - j) - (n - i)) (Nat.dvd_sub hdj hd)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < (n - i) - (n - j)) (Nat.dvd_sub hd hdj)
    omega
