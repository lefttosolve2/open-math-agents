import OMAStatements.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hlcm : (Finset.Icc 1 4).lcm id = (12 : ℕ) := by decide
  ext q
  change (q.Prime ∧ ∃ d : ℕ, d ∣ (Finset.Icc 1 4).lcm id ∧ q = 1 + d) ↔
    q ∈ ({2, 3, 5, 7, 13} : Finset ℕ)
  rw [hlcm]
  constructor
  · rintro ⟨hp, d, hd, rfl⟩
    have hle : d ≤ 12 := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> norm_num [Finset.mem_insert, Finset.mem_singleton] at *
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 1, by decide, rfl⟩
    · exact ⟨by decide, 2, by decide, rfl⟩
    · exact ⟨by decide, 4, by decide, rfl⟩
    · exact ⟨by decide, 6, by decide, rfl⟩
    · exact ⟨by decide, 12, by decide, rfl⟩
