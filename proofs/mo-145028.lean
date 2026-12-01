import OMAStatements.S_mo_145028

theorem OMA.solution : type_of% @OMA.S_mo_145028.main := by
  refine ⟨fun x y => ?_, ⟨max_eq_left (by norm_num), max_eq_right (by norm_num)⟩,
    fun x y hx hy h1 h2 => ?_⟩
  · nlinarith [sq_nonneg (x - y)]
  · constructor <;> linarith
