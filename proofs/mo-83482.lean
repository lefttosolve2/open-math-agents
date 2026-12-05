import OMAStatements.S_mo_83482

namespace OMA.P_mo_83482

theorem solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨fun t ht => by simp [ht.ne], fun z hz0 hzp δ hδ => ?_⟩
  refine ⟨δ / 2, by linarith, by linarith, ?_⟩
  rw [hzp (δ / 2) (by linarith) true, hz0 true]
  norm_num

end OMA.P_mo_83482

theorem OMA.solution : type_of% @OMA.S_mo_83482.main :=
  OMA.P_mo_83482.solution
