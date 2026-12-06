import OMAStatements.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have h4 := h (Real.pi / 4)
    have h2x : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2x, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four, Real.cos_pi_div_four] at h4
    have hs : Real.sqrt 2 / 2 ≠ 0 := by positivity
    have hmul : (a * (Real.sqrt 2 / 2) + b / 2) * (a * (Real.sqrt 2 / 2)) =
        (a * (Real.sqrt 2 / 2) + b) * (a * (Real.sqrt 2 / 2)) := by
      simpa using h4
    have hdiff : (b / 2) * (a * (Real.sqrt 2 / 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hb0 | har
    · right; linarith
    · rcases mul_eq_zero.mp har with ha0 | hs0
      · left; exact ha0
      · exact absurd hs0 hs
  · rintro (rfl | rfl) x <;> ring
