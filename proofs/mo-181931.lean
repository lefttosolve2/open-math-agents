import OMAStatements.S_mo_181931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  refine ⟨v + line target - line (det v), ?_, ?_, ?_⟩
  · simp [map_add, map_sub, hr]
  · simp [map_add, map_sub, hd]
  · simp [map_add, map_sub, hd, hdeg]
