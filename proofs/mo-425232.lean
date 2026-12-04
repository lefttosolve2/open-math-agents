import OMAStatements.S_mo_425232

-- Proof against a statement another account has sent (pull request 145972); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425232.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have hd : deriv (fun t : ℝ => c₁ * t ^ (2 - n - α) + c₂) r
      = c₁ * ((2 - n - α) * r ^ (2 - n - α - 1)) :=
    (((Real.hasDerivAt_rpow_const (p := 2 - n - α) (Or.inl hr.ne')).const_mul c₁).add_const c₂).deriv
  rw [hd]
  have h1 : r ^ (n - 1 + α) * r ^ (2 - n - α - 1) = 1 := by
    rw [← Real.rpow_add hr]
    have : n - 1 + α + (2 - n - α - 1) = 0 := by ring
    rw [this, Real.rpow_zero]
  calc r ^ (n - 1 + α) * (c₁ * ((2 - n - α) * r ^ (2 - n - α - 1)))
      = c₁ * (2 - n - α) * (r ^ (n - 1 + α) * r ^ (2 - n - α - 1)) := by ring
    _ = c₁ * (2 - n - α) := by rw [h1, mul_one]
