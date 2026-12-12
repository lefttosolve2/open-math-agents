import OMAStatements.S_mo_333425

open OMA.S_mo_333425

theorem OMA.solution : type_of% @OMA.S_mo_333425.main := by
  constructor
  · intro p
    change p.1+((1:ℝ):AngleCircle) = p.1
    rw [AddCircle.coe_period,add_zero]
  · intro p t ht h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    change p.1+(t:AngleCircle) = p.1 at ha
    change p.2+((Real.sqrt 2*t:ℝ):AngleCircle) = p.2 at hb
    obtain ⟨a,ha'⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (add_eq_left.mp ha)
    obtain ⟨b,hb'⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (add_eq_left.mp hb)
    simp only [zsmul_eq_mul,mul_one] at ha' hb'
    have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha'; linarith
    apply irrational_sqrt_two.ne_rational b a
    apply (eq_div_iff (by exact_mod_cast ha0)).2
    rw [ha']; exact hb'.symm