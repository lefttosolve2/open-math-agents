import OMAStatements.S_mo_181931

namespace OMA.P_mo_181931

theorem solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  refine ⟨v + line target - line (det v), ?_, ?_, ?_⟩
  · simp [map_sub, map_add, hr]
  · simp [map_sub, map_add, hd]
  · simp [map_sub, map_add, hd, hdeg]

end OMA.P_mo_181931

theorem OMA.solution : type_of% @OMA.S_mo_181931.main :=
  OMA.P_mo_181931.solution
