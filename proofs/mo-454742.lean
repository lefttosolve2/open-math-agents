import OMAStatements.S_mo_454742

theorem OMA.solution : type_of% @OMA.S_mo_454742.main := by
  intro a b c d x y hac hx1 hx2 hy1 hy2
  have h : (a - c) * (x - y) = 0 := by
    linear_combination hx1 - hx2 - hy1 + hy2
  have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hne)
