import OMAStatements.S_mse_2895885
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2895885.main := by
  intro K V _ _ _ v₁ v₂
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.zero_mem _
  · apply Submodule.span_mono
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
