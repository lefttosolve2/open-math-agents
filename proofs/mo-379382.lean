import OMAStatements.S_mo_379382

theorem OMA.solution : type_of% @OMA.S_mo_379382.main := fun a b c ha =>
  ⟨fun ⟨r, h1, h2⟩ => by linear_combination (-4 * a) * h1 + (2 * a * r + b) * h2,
    fun h => ⟨-b / (2 * a), by linear_combination (norm := skip) (-1 / (4 * a)) * h; field_simp; ring, by field_simp; ring⟩⟩
