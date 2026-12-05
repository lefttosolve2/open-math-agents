import OMAStatements.S_mo_56749

theorem OMA.solution : type_of% @OMA.S_mo_56749.main := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact Nat.add_le_add ha hb
  · intro ht
    refine ⟨min t m, t - min t m, min_le_right t m, ?_, ?_⟩
    · by_cases htm : t ≤ m
      · rw [min_eq_left htm]
        omega
      · have hmt : m ≤ t := by omega
        rw [min_eq_right hmt]
        omega
    · have hmin : min t m ≤ t := min_le_left t m
      omega
