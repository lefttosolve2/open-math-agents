import OMAStatements.S_mo_181931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  have hdet : det (v + line target - line (det v)) = target := by
    simp [map_add, map_sub, hd]
  refine ⟨v + line target - line (det v), ?_, hdet, ?_⟩
  · simp [map_add, map_sub, hr]
  · rw [hdet, hdeg]
