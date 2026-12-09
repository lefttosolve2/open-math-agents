import OMAStatements.S_mse_5011086
-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  constructor
  · rintro ⟨k, hk⟩
    have hev : Even k := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      obtain ⟨a, rfl⟩ := hodd
      have e : 2 ^ (2 * a + 1) = 2 * 4 ^ a := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have hm : 4 ^ a % 3 = 1 := by rw [Nat.pow_mod]; simp
      rw [e] at hk
      omega
    obtain ⟨j, rfl⟩ := hev
    have e : 2 ^ (j + j) = 4 ^ j := by
      rw [← two_mul, pow_mul]; norm_num
    have hj : 2 ≤ j := by
      by_contra hlt
      push_neg at hlt
      interval_cases j <;> simp at hk <;> omega
    exact ⟨j, hj, by rw [e] at hk; omega⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have h4 : 4 ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
    have hm : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; simp
    rw [← h4]
    omega