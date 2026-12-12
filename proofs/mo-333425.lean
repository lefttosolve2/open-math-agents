import OMAStatements.S_mo_333425

open OMA.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  constructor
  · intro p
    change p.1 + ((1 : ℝ) : AngleCircle) = p.1
    rw [AddCircle.coe_period, add_zero]
  · intro p t ht h
    have h₁ : p.1 + (t : AngleCircle) = p.1 + 0 := by
      simpa only [flow, add_zero] using congrArg Prod.fst h
    have h₂ : p.2 + ((Real.sqrt 2 * t : ℝ) : AngleCircle) = p.2 + 0 := by
      simpa only [flow, add_zero] using congrArg Prod.snd h
    obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (add_left_cancel h₁)
    obtain ⟨b, hb⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (add_left_cancel h₂)
    simp only [zsmul_eq_mul, mul_one] at ha hb
    apply irrational_sqrt_two.ne_rational b a
    rw [ha, eq_div_iff (ne_of_gt ht)]
    exact hb.symm
