-- Credit: @longvvy
import OMAStatements.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hl : (Finset.Icc 1 4).lcm id = 12 := by decide
  ext q
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, hl]
  constructor
  · rintro ⟨hq, d, hd, rfl⟩
    have hd12 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> first
      | (simp; done)
      | (exfalso; revert hd; decide)
      | (exfalso; revert hq; norm_num)

  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, 1, by norm_num, rfl⟩
    · exact ⟨by norm_num, 2, by norm_num, rfl⟩
    · exact ⟨by norm_num, 4, by norm_num, rfl⟩
    · exact ⟨by norm_num, 6, by norm_num, rfl⟩
    · exact ⟨by norm_num, 12, by norm_num, rfl⟩
