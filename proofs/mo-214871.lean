import OMAStatements.S_mo_214871

-- Sharp 2D plus-or-minus bound by parallelogram identity.
theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (x₁ + y₁), sq_nonneg (x₂ + y₂),
      sq_nonneg (x₁ - y₁), sq_nonneg (x₂ - y₂)]
  · intro m hm
    norm_num at hm ⊢
    omega


