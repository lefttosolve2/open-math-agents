import OMAStatements.S_mo_53739

open OMA.S_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨fun x hx => ?_, by norm_num, by norm_num, by norm_num⟩
  have hne : x + c ≠ 0 := by positivity
  have h0 : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id x).add_const c
  constructor
  · have h1 := (hasDerivAt_inv hne).comp x h0
    exact HasDerivAt.congr_deriv (f := fun y : ℝ => (y + c)⁻¹) h1 (mul_one _)
  · have h2 := ((hasDerivAt_inv (pow_ne_zero 2 hne)).comp x (h0.pow 2)).neg
    refine HasDerivAt.congr_deriv (f := fun y : ℝ => -((y + c) ^ 2)⁻¹) h2 ?_
    push_cast
    field_simp
