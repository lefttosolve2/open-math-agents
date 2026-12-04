import OMAStatements.S_mo_413328
open OMA.S_mo_413328

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  constructor
  · intro t x y
    simp only [flow, Prod.fst, Prod.snd]
    have h := Real.sin_sq_add_cos_sq (2*Real.pi*t)
    nlinarith
  constructor
  · intro x y; simp [flow, Real.sin_two_pi, Real.cos_two_pi]
  constructor
  · have h := (Real.hasDerivAt_sin (2*Real.pi*0)).comp 0
      ((hasDerivAt_id 0).const_mul (2*Real.pi))
    convert h using 1 <;> (try rfl) <;> simp [flow, Function.comp_def]
  · positivity