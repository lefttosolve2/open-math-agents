import OMAStatements.S_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    by_contra h
    push_neg at h
    obtain ⟨h1, h2⟩ := h
    nlinarith [h1, h2, hx, hy]
  · intro m hm
    push_neg
    constructor <;> nlinarith
