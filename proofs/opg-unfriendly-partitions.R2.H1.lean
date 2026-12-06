import OMAReductions.R_opg_unfriendly_partitions_R2

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R2.H1 := by
  intro V _ _ G ⟨coloring⟩
  let c : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv coloring
  refine ⟨c, fun v => ?_⟩
  have : IsEmpty {w : V // G.Adj v w ∧ c w = c v} :=
    ⟨fun w => c.valid w.property.1 w.property.2.symm⟩
  exact (Cardinal.mk_eq_zero _).trans_le zero_le

