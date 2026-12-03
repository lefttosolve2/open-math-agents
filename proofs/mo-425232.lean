import OMAStatements.S_mo_425232

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have hd : deriv (fun t : ℝ => c₁ * t ^ (2-n-α) + c₂) r = c₁ * ((2-n-α) * r ^ (2-n-α-1)) := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (2-n-α)) ((2-n-α) * r ^ (2-n-α-1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    exact ((h1.const_mul c₁).add_const c₂).deriv
  rw [hd]
  have : r ^ (n-1+α) * r ^ (2-n-α-1) = 1 := by
    rw [← Real.rpow_add hr]
    have : n - 1 + α + (2 - n - α - 1) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc r ^ (n-1+α) * (c₁ * ((2-n-α) * r ^ (2-n-α-1)))
      = c₁ * (2-n-α) * (r ^ (n-1+α) * r ^ (2-n-α-1)) := by ring
    _ = c₁ * (2-n-α) := by rw [this, mul_one]
