import OMAStatements.S_mo_210144
theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have h12 : (Finset.Icc 1 4).lcm id = 12 := by decide
  have hdiv : ∀ d : ℕ, d ∣ 12 → d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12 := by
    intro d hd
    have h1 : d ≤ 12 := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> simp_all
  ext q
  simp only [Set.mem_ofPred, h12]
  constructor
  · rintro ⟨hp, d, hd, rfl⟩
    rcases hdiv d hd with rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact absurd hp (by decide)
    · decide
    · decide
    · decide
  · intro hq
    rcases (show q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 by simpa using hq) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, 1, by decide, rfl⟩
    · exact ⟨by decide, 2, by decide, rfl⟩
    · exact ⟨by decide, 4, by decide, rfl⟩
    · exact ⟨by decide, 6, by decide, rfl⟩
    · exact ⟨by decide, 12, by decide, rfl⟩
