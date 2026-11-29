import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R2

/-! The shifted two-power divides the odd part of a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R2.H1 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  have ha : 0 < n.factorization 2 := by
    by_contra! hz
    have hd : 2 ∣ n := by
      rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;> decide
    exact (Nat.not_lt_of_ge hz) (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' hd)
  refine ⟨ha, ?_⟩
  obtain ⟨Q, _, _, hself, hsum⟩ := odd_component_data hn
  simp only [if_neg ha.ne', add_comm 1 (2 ^ n.factorization 2)] at hsum
  have hd := dvd_of_mul_right_eq _ hsum
  have hc : (2 ^ n.factorization 2 + 1).Coprime 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro h
    have := dvd_pow_self 2 ha.ne'
    omega
  have hn' := hc.dvd_of_dvd_mul_left hd
  conv at hn' => rhs; rw [hself]
  have hQ := (hc.pow_right _).dvd_of_dvd_mul_left hn'
  conv_rhs => lhs; rw [hself]
  simpa using hQ
