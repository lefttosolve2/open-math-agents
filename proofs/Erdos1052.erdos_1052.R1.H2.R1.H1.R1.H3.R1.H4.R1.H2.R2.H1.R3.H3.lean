import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3

/-! The only proper unitary divisor of a positive power of a prime is one. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R2_H1_R3.H3 := by
  intro n hn p k hp heq
  subst n
  by_cases hk : k = 0
  · subst k
    simpa [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] using hn
  have hlarge : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk
  have hproper : Erdos1052.properUnitaryDivisors (p ^ k) = {1} := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hdlt⟩, hdvd, hcop⟩
      obtain ⟨i, hik, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      by_cases hi : i = 0
      · simp [hi]
      have hilt : i < k := lt_of_le_of_ne hik (fun h => (lt_irrefl (p ^ k)) (h ▸ hdlt))
      rw [Nat.pow_div hik hp.pos, Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hi),
        Nat.coprime_pow_right_iff (Nat.sub_pos_of_lt hilt)] at hcop
      exact (hp.ne_one (by simpa [Nat.Coprime] using hcop)).elim
    · rintro rfl
      exact ⟨⟨le_rfl, hlarge⟩, one_dvd _, Nat.coprime_one_left _⟩
  unfold Erdos1052.IsUnitaryPerfect at hn
  rw [hproper, Finset.sum_singleton] at hn
  exact (ne_of_lt hlarge) hn.1
