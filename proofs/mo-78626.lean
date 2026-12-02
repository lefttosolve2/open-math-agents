import OMAStatements.S_mo_78626

theorem OMA.solution : type_of% @OMA.S_mo_78626.main := by
  constructor
  · intro p hp31 hpprime
    have hp0 : 0 ≤ p := Nat.zero_le p
    interval_cases p <;> norm_num at hpprime
    all_goals first
      | exact ⟨1100, by decide, by decide, by decide⟩
      | exact ⟨1101, by decide, by decide, by decide⟩
      | exact ⟨1102, by decide, by decide, by decide⟩
      | exact ⟨1104, by decide, by decide, by decide⟩
      | exact ⟨1105, by decide, by decide, by decide⟩
      | exact ⟨1106, by decide, by decide, by decide⟩
  constructor
  · norm_num
  constructor
  · norm_num
  constructor
  · norm_num
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    have hlo : 1085 < n := hn.1
    have hhi : n < 1116 := hn.2
    interval_cases n <;> norm_num
