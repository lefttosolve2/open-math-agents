import OMAStatements.S_mo_263432

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · intro x₁ y₁ x₂ y₂ hx₁0 hx₁1 hy₁0 hy₁1 hx₂0 hx₂1 hy₂0 hy₂1
    nlinarith
