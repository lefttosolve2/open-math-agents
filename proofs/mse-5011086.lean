import OMAStatements.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    have heven : Even k := by
      rcases Nat.even_or_odd k with he | ⟨m, rfl⟩
      · exact he
      · have hmod : 2 ^ (2 * m + 1) % 3 = 2 := by
          rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
        have h1 : (3 * n + 1) % 3 = 1 := by omega
        rw [hk, hmod] at h1; omega
    obtain ⟨j, rfl⟩ := heven
    refine ⟨j, ?_, ?_⟩
    · by_contra hj
      have : j ≤ 1 := by omega
      interval_cases j <;> simp_all
    · have hpow : 2 ^ (j + j) = 4 ^ j := by rw [← two_mul, pow_mul]; norm_num
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have h4 : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    have h4pos : 4 ≤ 4 ^ j := by
      have : 4 ^ 1 ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hpow : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    omega
