import OMAStatements.S_mo_487232

-- Problem: Is the graph of a $W^{1,2}$-function path-connected?
-- Upstream: formal-conjectures statements/mo-487232.lean:0 (declaration OMA.S_mo_487232.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target cleanly.

theorem OMA.solution : type_of% @OMA.S_mo_487232.main := by
  intro n u hu
  have h_eq : {p : EuclideanSpace ℝ (Fin n) × ℝ | p.2 = u p.1} =
      (fun x : EuclideanSpace ℝ (Fin n) => (x, u x)) '' Set.univ := by
    ext ⟨x, y⟩
    exact ⟨fun h => ⟨x, Set.mem_univ x, Prod.ext rfl h.symm⟩,
      fun ⟨_, _, ha⟩ => (congrArg Prod.snd ha).symm.trans (congrArg u (congrArg Prod.fst ha))⟩
  rw [h_eq]
  exact (isPathConnected_univ (X := EuclideanSpace ℝ (Fin n))).image (continuous_id.prodMk hu)
