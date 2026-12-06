import OMAStatements.S_mo_425232

/-!
# Radial flux for the weighted Laplace equation

We prove `OMA.S_mo_425232.main`: for `r > 0`, differentiating `c₁ * t ^ (2 - n - α) + c₂`
at `r` via `Real.hasDerivAt_rpow_const` and combining powers
`r ^ (n - 1 + α) * r ^ (1 - n - α) = 1` gives radial flux `c₁ * (2 - n - α)`.
-/

/-- Proof of `OMA.S_mo_425232.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have hpow : HasDerivAt (fun t : ℝ => t ^ (2 - n - α)) ((2 - n - α) * r ^ (2 - n - α - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hfn : HasDerivAt (fun t : ℝ => c₁ * t ^ (2 - n - α) + c₂)
      (c₁ * ((2 - n - α) * r ^ (2 - n - α - 1))) r :=
    (hpow.const_mul c₁).add_const c₂
  rw [hfn.deriv]
  calc
    r ^ (n - 1 + α) * (c₁ * ((2 - n - α) * r ^ (2 - n - α - 1)))
      = c₁ * (2 - n - α) * (r ^ (n - 1 + α) * r ^ (2 - n - α - 1)) := by ring
    _ = c₁ * (2 - n - α) * r ^ ((n - 1 + α) + (2 - n - α - 1)) := by
        rw [← Real.rpow_add hr]
    _ = c₁ * (2 - n - α) * r ^ (0 : ℝ) := by
        congr 2; ring
    _ = c₁ * (2 - n - α) := by simp
