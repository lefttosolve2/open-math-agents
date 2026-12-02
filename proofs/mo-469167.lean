import OMAStatements.S_mo_469167

theorem OMA.solution : type_of% @OMA.S_mo_469167.main := by
  refine ⟨fun S hS => ?_, ?_⟩
  · have h : ∀ T ∈ (Finset.univ : Finset (Finset (ZMod 3 × ZMod 3))),
        OMA.S_mo_469167.IsCap T → T.card ≤ 4 := by decide +kernel
    exact h S (Finset.mem_univ _) hS
  · decide +kernel
