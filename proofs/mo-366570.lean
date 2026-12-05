import OMAStatements.S_mo_366570

open OMA.S_mo_366570

theorem OMA.S_mo_366570.nested_deform_hasDerivAt {n : ℕ} (b c : Bil n) (x y z : V n) :
    HasDerivAt (fun t => deform b c t x (deform b c t y z))
      (b x (c y z) + c x (b y z)) 0 := by
  have expand (t : ℝ) : deform b c t x (deform b c t y z) =
      b x (b y z) + t • (b x (c y z) + c x (b y z)) + (t * t) • c x (c y z) := by
    simp only [deform, map_add, map_smul, smul_add, smul_smul, add_assoc]
  simp only [expand]
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' 0
  have hsq : HasDerivAt (fun t : ℝ => t * t) 0 0 := by
    simpa only [mul_zero, zero_mul, add_zero] using hid.fun_mul hid
  simpa only [one_smul, zero_smul, zero_add, add_zero] using
    ((hasDerivAt_const (0 : ℝ) (b x (b y z))).fun_add
      (hid.smul_const (b x (c y z) + c x (b y z)))).fun_add
      (hsq.smul_const (c x (c y z)))

theorem OMA.solution : type_of% @OMA.S_mo_366570.main := by
  intro n b c x y z
  simpa only [jac, add_assoc] using
    ((nested_deform_hasDerivAt b c x y z).fun_add
      (nested_deform_hasDerivAt b c y z x)).fun_add
      (nested_deform_hasDerivAt b c z x y)
