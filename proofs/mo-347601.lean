import OMAStatements.S_mo_347601

theorem OMA.solution : type_of% @OMA.S_mo_347601.main := by
  intro a b x t hx
  constructor
  · intro h
    have hp : (b - a / x - t) * (b - t) = 0 := by linarith
    rcases mul_eq_zero.mp hp with h | h
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) <;> ring