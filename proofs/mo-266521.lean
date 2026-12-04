import OMAStatements.S_mo_266521

-- Problem: mo-266521
-- Upstream: formal-conjectures statements/mo-266521.lean (declaration OMA.S_mo_266521.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Translations are bijections; inversion reverses products.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  exact ⟨fun a => ⟨(Equiv.mulLeft a).bijective, (Equiv.mulRight a).bijective⟩,
    ⟨Equiv.inv G, Equiv.inv G, Equiv.inv G, fun a b => mul_inv_rev a b⟩⟩
