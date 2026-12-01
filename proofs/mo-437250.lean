import OMAStatements.S_mo_437250

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb h1 h2
  have e1 : b₁ * w₁ ^ q ^ n = -(b₂ * w₂ ^ q ^ n) := eq_neg_of_add_eq_zero_left h1
  have e2 : b₁ * w₁ ^ q ^ m = -(b₂ * w₂ ^ q ^ m) := eq_neg_of_add_eq_zero_left h2
  have key : b₁ * (w₁ ^ q ^ n * w₂ ^ q ^ m) = b₁ * (w₁ ^ q ^ m * w₂ ^ q ^ n) := by
    calc b₁ * (w₁ ^ q ^ n * w₂ ^ q ^ m) = (b₁ * w₁ ^ q ^ n) * w₂ ^ q ^ m := by ring
      _ = -(b₂ * w₂ ^ q ^ n) * w₂ ^ q ^ m := by rw [e1]
      _ = -(b₂ * w₂ ^ q ^ m) * w₂ ^ q ^ n := by ring
      _ = (b₁ * w₁ ^ q ^ m) * w₂ ^ q ^ n := by rw [e2]
      _ = b₁ * (w₁ ^ q ^ m * w₂ ^ q ^ n) := by ring
  exact mul_left_cancel₀ hb key
