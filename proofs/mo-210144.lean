import OMAStatements.S_mo_210144

open OMA.S_mo_210144

theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := by decide
  ext q
  simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  rw [hlcm]
  constructor
  · rintro ⟨hq, d, hd, rfl⟩
    have hdle : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> norm_num at *
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, 1, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 6, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 12, by norm_num, by norm_num⟩
