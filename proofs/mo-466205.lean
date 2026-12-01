import OMAStatements.S_mo_466205

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range (fun n : ℤ => (n : ℝ)), ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h => hne (by rw [h])
    have : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|m - n| : ℤ) : ℝ) := by exact_mod_cast this
    simpa [Int.cast_abs, Int.cast_sub] using h2
  · intro x
    refine ⟨(round x : ℤ), ⟨round x, rfl⟩, ?_⟩
    exact abs_sub_round x
