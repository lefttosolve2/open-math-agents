import OMAStatements.S_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  constructor
  · intro x hx
    have hn : x+c ≠ 0 := ne_of_gt (by linarith)
    have h1 := (hasDerivAt_id x).add_const c
    constructor
    · have h := h1.inv hn
      simp only [Pi.pow_apply, id_eq] at h
      convert h using 1 <;> (try simp only [id_eq]) <;> first | rfl | (field_simp <;> ring)
    · have h := ((h1.pow 2).inv (pow_ne_zero 2 hn)).neg
      simp only [Pi.pow_apply, id_eq] at h
      convert h using 1 <;> (try simp only [id_eq]) <;> first | rfl | (field_simp <;> ring)
  · norm_num