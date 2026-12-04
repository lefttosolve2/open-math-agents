import OMAStatements.S_mo_473435

-- Problem: Which sentences are "strategically preserved"?
-- Upstream: formal-conjectures statements/mo-473435.lean:0 (declaration OMA.S_mo_473435.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => Set.Iic n, ?_, ?_, ?_⟩
  · intro n
    exact Set.Iic_subset_Iic.mpr (Nat.le_succ n)
  · intro n
    refine ⟨n, Set.mem_Iic.mpr le_rfl, fun y hy => ⟨y, hy, Set.mem_Iic.mp hy, le_rfl⟩⟩
  · rintro ⟨x, -, hx⟩
    obtain ⟨z, -, hxz, hzy⟩ := hx (x + 1) (Set.mem_iUnion.mpr ⟨x + 1, Set.mem_Iic.mpr le_rfl⟩)
    omega
