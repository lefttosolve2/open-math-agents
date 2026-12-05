import OMAStatements.S_mo_227735

-- Problem: mo-227735
-- Upstream: formal-conjectures statements/mo-227735.lean (declaration OMA.S_mo_227735.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. L is affine in each variable; derivatives of linear functions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227735.main := by
  intro a b x y t
  unfold OMA.S_mo_227735.L
  refine ⟨by ring, ?_, ?_, ?_⟩
  · simpa using ((hasDerivAt_id t).mul_const (max a b)).const_add (a * x + b * y)
  · simpa using (((hasDerivAt_id x).const_mul a).add_const (b * y)).add_const (t * max a b)
  · have := ((hasDerivAt_id y).const_mul b).const_add (a * x)
    simpa using this.add_const (t * max a b)
