import OMAStatements.S_mo_266521

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  refine ⟨fun a => ⟨(Equiv.mulLeft a).bijective, (Equiv.mulRight a).bijective⟩, ?_⟩
  refine ⟨Equiv.inv G, Equiv.inv G, Equiv.inv G, ?_⟩
  intro a b
  exact mul_inv_rev a b
