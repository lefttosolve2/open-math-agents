import OMAStatements.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  have h4 : ∀ j : ℕ, 4 ^ j % 3 = 1 := by
    intro j; rw [Nat.pow_mod]; norm_num
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have e : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
      rw [e] at hk
      refine ⟨j, ?_, by omega⟩
      by_contra hj
      interval_cases j <;> simp at hk <;> omega
    · have e : 2 ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
      rw [e] at hk
      have := h4 j
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have e : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    rw [e]
    have := h4 j
    have : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
    omega
