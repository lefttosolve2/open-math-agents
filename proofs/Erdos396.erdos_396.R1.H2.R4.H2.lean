import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4

-- Credit: @samyycX
-- Passing to the remainder preserves divisibility of m + j.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4.H2 := by
  intro m j p r hp hj hjp hd s hs1 hsr
  have hpq := Nat.le_self_pow (by omega : s ≠ 0) p
  have hdiv : p ^ s ∣ m % p ^ s + j := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.add_mod, Nat.mod_mod] using
      Nat.mod_eq_zero_of_dvd ((pow_dvd_pow p hsr).trans hd)
  have := Nat.le_of_dvd (Nat.add_pos_right _ hj) hdiv
  omega
