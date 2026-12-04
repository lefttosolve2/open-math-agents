import OMAStatements.S_mo_335417

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  refine ⟨⟨|D|, by rw [Int.cast_abs]⟩, fun h => ?_⟩
  have h2 : ((|D| : ℤ) : ℚ) * 3 = 2 := by
    rw [Int.cast_abs]
    linarith
  have h3 : (|D| : ℤ) * 3 = 2 := by exact_mod_cast h2
  generalize |D| = k at h3
  omega
