import OMAStatements.S_mo_425232

namespace OMA.P_mo_425232

open OMA.S_mo_425232

theorem solution : ∀ (n α c₁ c₂ r : ℝ), 0 < r →
    r ^ (n-1+α) * deriv (fun t : ℝ => c₁ * t ^ (2-n-α) + c₂) r =
      c₁ * (2-n-α) := by
  intro n α c₁ c₂ r hr
  have hd : HasDerivAt (fun t : ℝ => c₁ * t ^ (2 - n - α) + c₂)
      (c₁ * ((2 - n - α) * r ^ (2 - n - α - 1))) r := by
    have hp := Real.hasDerivAt_rpow_const (p := 2 - n - α) (x := r) (Or.inl hr.ne')
    simpa using (hp.const_mul c₁).add_const c₂
  rw [hd.deriv]
  calc
    r ^ (n - 1 + α) * (c₁ * ((2 - n - α) * r ^ (2 - n - α - 1)))
        = c₁ * (2 - n - α) * (r ^ (n - 1 + α) * r ^ (2 - n - α - 1)) := by ring
    _ = c₁ * (2 - n - α) * r ^ ((n - 1 + α) + (2 - n - α - 1)) := by rw [← Real.rpow_add hr]
    _ = c₁ * (2 - n - α) * r ^ (0 : ℝ) := by congr 2; ring
    _ = c₁ * (2 - n - α) := by rw [Real.rpow_zero, mul_one]

end OMA.P_mo_425232

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := OMA.P_mo_425232.solution
