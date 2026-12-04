import OMAStatements.S_mo_430668

theorem OMA.solution : type_of% @OMA.S_mo_430668.main := by
  intro K _
  constructor
  · intro a b c d ha hac had
    constructor
    · field_simp [ha]
      linear_combination hac
    · field_simp [ha]
      calc
        d * a ^ 2 = (a * d) * a := by ring
        _ = (b * c) * a := by rw [had]
        _ = b * (a * c) := by ring
        _ = b * b ^ 2 := by rw [hac]
        _ = b ^ 3 := by ring
  · intro a t
    refine ⟨by ring, by ring, by ring⟩
