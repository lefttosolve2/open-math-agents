import OMAStatements.S_mo_466305

theorem OMA.solution : type_of% @OMA.S_mo_466305.main := fun x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ =>
  ⟨fun h => ⟨by linear_combination (h 1 + h (-1)) / 2 - h 0, by linear_combination (h (-1) - h 1) / 2, by linear_combination h 0⟩,
    fun ⟨e1, e2, e3⟩ t => by linear_combination t ^ 2 * e1 - t * e2 + e3⟩
