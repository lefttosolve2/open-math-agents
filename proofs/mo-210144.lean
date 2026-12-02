import OMAStatements.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have lcm_value : (Finset.Icc 1 4).lcm id = 12 := by decide
  rw [lcm_value]
  ext q
  change (q.Prime ∧ ∃ d : ℕ, d ∣ 12 ∧ q = 1 + d) ↔ q ∈ ({2, 3, 5, 7, 13} : Finset ℕ)
  have check : ∀ d : Fin 13, d.val ∣ 12 → (1 + d.val).Prime →
      1 + d.val ∈ ({2, 3, 5, 7, 13} : Finset ℕ) := by decide
  constructor
  · rintro ⟨hp, d, hd, rfl⟩
    exact check ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hp
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, 1, by decide, rfl⟩
    · exact ⟨by decide, 2, by decide, rfl⟩
    · exact ⟨by decide, 4, by decide, rfl⟩
    · exact ⟨by decide, 6, by decide, rfl⟩
    · exact ⟨by decide, 12, by decide, rfl⟩
