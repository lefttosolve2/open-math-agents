import OMAStatements.S_mo_102644

theorem OMA.solution : type_of% @OMA.S_mo_102644.main := by
  refine ⟨fun x => by dsimp [OMA.S_mo_102644.reflectZero]; ring,
    fun x => by dsimp [OMA.S_mo_102644.reflectOne]; ring,
    fun x => by dsimp [OMA.S_mo_102644.reflectOne, OMA.S_mo_102644.reflectZero]; ring, ?_⟩
  intro x
  let k : ℤ := ⌊x / 2⌋
  let t : ℝ := x - 2 * (k : ℝ)
  have ht0 : 0 ≤ t := by
    have hk := Int.floor_le (x / 2)
    dsimp [t, k]
    linarith
  have ht2 : t < 2 := by
    have hk := Int.lt_floor_add_one (x / 2)
    dsimp [t, k]
    linarith
  have hex : ∃ y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ OMA.S_mo_102644.orbit x y := by
    by_cases ht1 : t ≤ 1
    · refine ⟨t, ⟨ht0, ht1⟩, k, Or.inl ?_⟩
      dsimp [t]; ring
    · refine ⟨2 - t, ⟨by linarith, by linarith⟩, k + 1, Or.inr ?_⟩
      dsimp [t]; push_cast; ring
  obtain ⟨y, hy, hyo⟩ := hex
  refine ⟨y, ⟨hy, hyo⟩, ?_⟩
  rintro z ⟨hz, hzo⟩
  obtain ⟨m₁, hm₁ | hm₁⟩ := hzo <;> obtain ⟨m₂, hm₂ | hm₂⟩ := hyo
  · have hdiff : z - y = 2 * ((m₂ - m₁ : ℤ) : ℝ) := by push_cast; linarith
    have hb1 : (-1 : ℝ) ≤ 2 * ((m₂ - m₁ : ℤ) : ℝ) := by linarith [hz.1, hy.2]
    have hb2 : 2 * ((m₂ - m₁ : ℤ) : ℝ) ≤ 1 := by linarith [hz.2, hy.1]
    have hm : (m₂ - m₁ : ℤ) = 0 := by
      have h1 : (-1 : ℝ) < (m₂ - m₁ : ℤ) := by linarith
      have h2 : ((m₂ - m₁ : ℤ) : ℝ) < 1 := by linarith
      exact_mod_cast (show (m₂ - m₁ : ℤ) = 0 by
        have : -1 < m₂ - m₁ := by exact_mod_cast h1
        have : m₂ - m₁ < 1 := by exact_mod_cast h2
        omega)
    rw [hm] at hdiff; push_cast at hdiff; linarith
  · have hsum : z + y = 2 * ((m₂ - m₁ : ℤ) : ℝ) := by push_cast; linarith
    have hb1 : (0 : ℝ) ≤ ((m₂ - m₁ : ℤ) : ℝ) := by linarith [hz.1, hy.1]
    have hb2 : ((m₂ - m₁ : ℤ) : ℝ) ≤ 1 := by linarith [hz.2, hy.2]
    have hm : m₂ - m₁ = 0 ∨ m₂ - m₁ = 1 := by
      have : 0 ≤ m₂ - m₁ := by exact_mod_cast hb1
      have : m₂ - m₁ ≤ 1 := by exact_mod_cast hb2
      omega
    rcases hm with h0 | h1
    · rw [h0] at hsum; push_cast at hsum; linarith [hz.1, hy.1]
    · rw [h1] at hsum; push_cast at hsum; linarith [hz.2, hy.2]
  · have hsum : z + y = 2 * ((m₁ - m₂ : ℤ) : ℝ) := by push_cast; linarith
    have hb1 : (0 : ℝ) ≤ ((m₁ - m₂ : ℤ) : ℝ) := by linarith [hz.1, hy.1]
    have hb2 : ((m₁ - m₂ : ℤ) : ℝ) ≤ 1 := by linarith [hz.2, hy.2]
    have hm : m₁ - m₂ = 0 ∨ m₁ - m₂ = 1 := by
      have : 0 ≤ m₁ - m₂ := by exact_mod_cast hb1
      have : m₁ - m₂ ≤ 1 := by exact_mod_cast hb2
      omega
    rcases hm with h0 | h1
    · rw [h0] at hsum; push_cast at hsum; linarith [hz.1, hy.1]
    · rw [h1] at hsum; push_cast at hsum; linarith [hz.2, hy.2]
  · have hdiff : z - y = 2 * ((m₁ - m₂ : ℤ) : ℝ) := by push_cast; linarith
    have hb1 : (-1 : ℝ) < ((m₁ - m₂ : ℤ) : ℝ) := by linarith [hz.1, hy.2]
    have hb2 : ((m₁ - m₂ : ℤ) : ℝ) < 1 := by linarith [hz.2, hy.1]
    have hm : m₁ - m₂ = 0 := by
      have : -1 < m₁ - m₂ := by exact_mod_cast hb1
      have : m₁ - m₂ < 1 := by exact_mod_cast hb2
      omega
    rw [hm] at hdiff; push_cast at hdiff; linarith
