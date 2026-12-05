import OMAStatements.S_mo_181931

open OMA.S_mo_181931

namespace OMA.P_mo_181931

end OMA.P_mo_181931

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  have h : det (v + line target - line (det v)) = target := by
    rw [map_sub, map_add, hd, hd]
    abel
  refine ⟨v + line target - line (det v), ?_, h, ?_⟩
  · rw [map_sub, map_add, hr, hr]
    ring
  · rw [h, hdeg]
