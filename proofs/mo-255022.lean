import OMAStatements.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z hy hx
  constructor
  · unfold OMA.S_mo_255022.S
    have h₁ : p + q * y * x - x = p + q * x * y - x := by ring
    have h₂ : p + q * y * x - y = p + q * x * y - y := by ring
    rw [h₁, h₂]
    field_simp <;> ring
  · ring
