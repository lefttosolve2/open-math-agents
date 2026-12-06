import OMAStatements.S_mo_425232

open OMA.S_mo_425232

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have hd := ((hasDerivAt_const r c₁).mul
      (Real.hasDerivAt_rpow_const (x := r) (p := 2-n-α) (Or.inl hr.ne'))).add
      (hasDerivAt_const r c₂)
  have hd' : HasDerivAt (fun t : ℝ => c₁ * t ^ (2-n-α) + c₂)
      (c₁ * ((2-n-α) * r ^ (1-n-α))) r := by
    simp only [zero_mul, zero_add, add_zero] at hd
    have he : 2-n-α-1 = 1-n-α := by ring
    rw [he] at hd
    exact hd
  rw [hd'.deriv]
  have hpow : r ^ (n-1+α) * r ^ (1-n-α) = 1 := by
    rw [← Real.rpow_add hr]
    convert Real.rpow_zero r using 1 <;> ring
  calc
    r ^ (n-1+α) * (c₁ * ((2-n-α) * r ^ (1-n-α))) =
        c₁ * (2-n-α) * (r ^ (n-1+α) * r ^ (1-n-α)) := by ring
    _ = c₁ * (2-n-α) := by rw [hpow, mul_one]