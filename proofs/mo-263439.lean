import OMAStatements.S_mo_263439

-- Problem: mo-263439
-- Upstream: formal-conjectures statements/mo-263439.lean (declaration OMA.S_mo_263439.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Every power x^n lies in the compact, hence bounded, set S.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263439.main := by
  intro A _ S hS
  obtain ⟨C, hC⟩ := hS.isBounded.exists_norm_le
  exact ⟨C, fun x hx n => hC _ (S.pow_mem hx n)⟩
