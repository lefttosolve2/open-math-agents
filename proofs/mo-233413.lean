import OMAStatements.S_mo_233413

open OMA.S_mo_233413 in
theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨mul, h⟩
  have h0 : (0 : I) ≠ 1 := by
    intro h01
    have := congrArg Subtype.val h01
    norm_num at this
  have e : leftHalf (1 : I) = rightHalf (0 : I) := by
    apply Subtype.ext
    simp [leftHalf, rightHalf]
  have h1 := (h (ContinuousMap.const I 0) (ContinuousMap.const I 1) 1).1
  have h2 := (h (ContinuousMap.const I 0) (ContinuousMap.const I 1) 0).2
  rw [e] at h1
  rw [h1] at h2
  exact h0 (by simpa using h2)
