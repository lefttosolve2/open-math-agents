import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro p hp hp5
  have hp2 : p % 2 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    rcases h with h | h <;> exact Nat.dvd_of_mod_eq_zero (by omega)
  · intro h
    rcases h with h | h <;> exact Nat.dvd_of_mod_eq_zero (by omega)
