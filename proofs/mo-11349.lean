import OMAStatements.S_mo_11349

theorem OMA.solution : type_of% @OMA.S_mo_11349.main := by
  have h2 : ∀ a b c : ℤ, a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 0 → ∃ a', a = 2 * a' := fun a b c h =>
    ⟨a / 2, by
      rcases Int.emod_two_eq_zero_or_one a with hm | hm
      · omega
      · exfalso
        have : (2 * (a / 2) + 1) ^ 3 = 2 * (4 * (a / 2) ^ 3 + 6 * (a / 2) ^ 2 + 3 * (a / 2)) + 1 := by ring
        rw [show 2 * (a / 2) + 1 = a by omega] at this; omega⟩
  have desc : ∀ m (a b c : ℤ), a.natAbs + b.natAbs + c.natAbs = m →
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b c hm h
      by_cases h0 : m = 0
      · omega
      obtain ⟨a', rfl⟩ := h2 a b c h
      obtain ⟨b', rfl⟩ := h2 b c a' (by nlinarith only [h])
      obtain ⟨c', rfl⟩ := h2 c a' b' (by nlinarith only [h])
      have hlt : a'.natAbs + b'.natAbs + c'.natAbs < m := by
        simp [Int.natAbs_mul] at hm; omega
      obtain ⟨rfl, rfl, rfl⟩ := ih _ hlt a' b' c' rfl (by nlinarith only [h])
      simp
  intro x y z h
  rw [← Rat.num_div_den x, ← Rat.num_div_den y, ← Rat.num_div_den z] at h ⊢
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hz : (z.den : ℚ) ≠ 0 := by exact_mod_cast z.den_nz
  field_simp at h
  have hi : (x.num * y.den * z.den) ^ 3 + 2 * (y.num * x.den * z.den) ^ 3 +
      4 * (z.num * x.den * y.den) ^ 3 = 0 := by
    have : ((x.num * y.den * z.den : ℤ) : ℚ) ^ 3 + 2 * ((y.num * x.den * z.den : ℤ) : ℚ) ^ 3 +
        4 * ((z.num * x.den * y.den : ℤ) : ℚ) ^ 3 = 0 := by
      push_cast; linear_combination h
    exact_mod_cast this
  obtain ⟨h1, h2, h3⟩ := desc _ _ _ _ rfl hi
  simp [x.den_nz, y.den_nz, z.den_nz] at h1 h2 h3
  simp [h1, h2, h3]
