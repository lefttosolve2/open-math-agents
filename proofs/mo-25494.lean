import OMAStatements.S_mo_25494

-- Problem: Dirichlet boundary conditions
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_25494.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  refine ⟨?_, ?_⟩
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := du)
      (f' := fun x => -f x) (a := a) (b := b) (fun x _ => hdu x) hf.neg
    rw [intervalIntegral.integral_neg, ha, hb] at h
    linarith
  · intro c x
    exact (hu x).add_const c
