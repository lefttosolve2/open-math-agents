import OMAStatements.S_mo_279514

-- Problem: mo-279514
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨by simp only [OMA.S_mo_279514.F]; ring, ?_, ?_⟩
  · have h0 : OMA.S_mo_279514.F a x y 0 = 2*x-3*y-1 := by
      simp only [OMA.S_mo_279514.F]
      ring
    rw [h0]
    constructor <;> intro h <;> linear_combination h
  · have e : (fun v : ℂ => OMA.S_mo_279514.F a v y 0) = fun v => 2*v - (3*y+1) := by
      funext v
      simp only [OMA.S_mo_279514.F]
      ring
    rw [e]
    have h : HasDerivAt (fun v : ℂ => 2*v - (3*y+1)) (2*1) x :=
      ((hasDerivAt_id' x).const_mul 2).sub_const _
    rw [h.deriv, mul_one]
