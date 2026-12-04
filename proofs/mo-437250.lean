import OMAStatements.S_mo_437250

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb₁ h1 h2
  have h : b₁ * (w₁ ^ (q ^ n) * w₂ ^ (q ^ m) - w₁ ^ (q ^ m) * w₂ ^ (q ^ n)) = 0 := by
    linear_combination w₂ ^ (q ^ m) * h1 - w₂ ^ (q ^ n) * h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hb₁)
