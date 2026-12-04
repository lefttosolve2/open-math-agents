import OMAStatements.S_mo_344209

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u y
    have h : (u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2 = ((u ^ 2 - 1) * u) ^ 2 := by
      ring
    rw [h, sq_eq_sq_iff_eq_or_eq_neg]
  · intro u
    rw [CharZero.eq_neg_self_iff, mul_eq_zero, sub_eq_zero, sq_eq_one_iff, or_comm]
  · intro u hu
    rcases hu with rfl | rfl | rfl <;> norm_num
