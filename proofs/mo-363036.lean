import OMAStatements.S_mo_363036
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  let S : Set ℝ := {0, 1}
  have hS : ∀ x ∈ S, 1 - x ∈ S := by
    intro x hx
    rcases hx with rfl | rfl <;> simp [S]
  refine ⟨S, inferInstance, ⟨⟨0, by simp [S]⟩⟩, isCompact_univ,
    fun x => ⟨1 - x.1, hS x.1 x.2⟩,
    (continuous_const.sub continuous_subtype_val).subtype_mk _, ?_⟩
  intro x h
  have h1 := congrArg Subtype.val h
  simp only at h1
  rcases x.2 with h0 | h0
  · rw [h0] at h1; norm_num at h1
  · rw [Set.mem_singleton_iff.mp h0] at h1; norm_num at h1
