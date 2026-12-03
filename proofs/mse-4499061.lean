import OMAStatements.S_mse_4499061

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd' with h | ⟨m, hm⟩
    · exact absurd h h2
    · exact ⟨m, hm⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact absurd hp (by norm_num)
    · exact h
  simp only [show 2 * m + 1 - 1 = 2 * m by omega, show 2 * m / 2 = m by omega]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h4 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  refine ⟨?_, by omega, ?_⟩
  · have e1 : 2 ^ (2 * m + 1) = 2 * (2 ^ m) ^ 2 := by ring
    have e2 : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by ring
    rw [e1, e2]
    obtain ⟨x, hx⟩ : ∃ x, 2 ^ m = x + 1 := ⟨2 ^ m - 1, by omega⟩
    rw [hx]
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  · have hodd : Odd (2 ^ m - 1) := by
      have : Even (2 ^ m) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
      rcases this with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have : 2 ^ m + 1 = (2 ^ m - 1) + 2 := by omega
    rw [this, Nat.coprime_self_add_left]
    exact Nat.coprime_two_left.mpr hodd
