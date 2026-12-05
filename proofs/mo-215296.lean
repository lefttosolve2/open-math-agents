import OMAStatements.S_mo_215296

open OMA.S_mo_215296

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr hr1
  have hs (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < x^2+y^2 := by
    rcases h with hx | hy
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    have hp := mul_pos (sub_pos.mpr hr1) (hs x y h)
    have hn := mul_nonneg (le_of_lt hr) (sq_nonneg (x+y))
    nlinarith
  · intro x y h
    have hp := mul_pos (sub_pos.mpr hr1) (hs x y h)
    have hn := mul_nonneg (le_of_lt hr) (sq_nonneg (x-y))
    nlinarith
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [R] at h01
    linarith
  · unfold D
    simp only [sub_eq_add_neg, neg_neg]
    rw [add_comm (Real.log (1+r)^2) (Real.log (1 + -r)^2)]