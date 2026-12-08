import OMAStatements.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  have h4 : ∀ j : ℕ, 4 ^ j % 3 = 1 := by
    intro j
    rw [Nat.pow_mod]
    norm_num
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have e : 2 ^ (2 * j) = 4 ^ j := by
        rw [pow_mul]
        norm_num
      rw [e] at hk
      refine ⟨j, ?_, by omega⟩
      by_contra hj
      have hj' : j ≤ 1 := by omega
      have h5 : 4 ^ j ≤ 4 ^ 1 := Nat.pow_le_pow_right (by norm_num) hj'
      omega
    · exfalso
      have e : 2 ^ (2 * j + 1) = 2 * 4 ^ j := by
        rw [pow_succ, pow_mul]
        norm_num
        ring
      rw [e] at hk
      have h5 := h4 j
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have e : 2 ^ (2 * j) = 4 ^ j := by
      rw [pow_mul]
      norm_num
    rw [e]
    have h5 := h4 j
    omega
