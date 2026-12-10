import OMAStatements.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  show {q : ℕ | q.Prime ∧ ∃ d : ℕ, d ∣ (Finset.Icc 1 4).lcm id ∧ q = 1 + d} = ({2, 3, 5, 7, 13} : Finset ℕ)
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := by decide
  simp only [hlcm]
  ext q
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, d, hd, rfl⟩
    have h1 : d ∈ (12 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hd, by norm_num⟩
    have hmem : d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
      rwa [show (12 : ℕ).divisors = ({1, 2, 3, 4, 6, 12} : Finset ℕ) from by decide] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact absurd hp (by norm_num)
    · norm_num
    · norm_num
    · norm_num
  · intro hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 1, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 6, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 12, by norm_num, by norm_num⟩
