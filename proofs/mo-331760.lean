import OMAStatements.S_mo_331760

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if (1 : ℝ) / 2 < x then 2 * x else 2 * x - 1,
    ?_, ?_, ?_, Set.Ioo_infinite (by norm_num), ?_⟩
  · intro x hx
    exact ⟨mul_ne_zero two_ne_zero hx.1.ne', by ring⟩
  · intro x hx
    simp only [if_pos hx.1]
    refine ⟨by linarith [hx.1], by ring, ?_, trivial⟩
    nlinarith [hx.1]
  · intro x hx
    simp only [if_neg hx.2.le.not_gt]
    refine ⟨by linarith [hx.2], by ring, ?_, by linarith⟩
    nlinarith [hx.2]
  · intro x hx y hy he
    have h : (x - y) * (x + y) = 0 := by nlinarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith [hx.1, hy.1]))
