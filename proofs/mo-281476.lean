import OMAStatements.S_mo_281476
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_281476.main := by
  intro E _ _ _ x
  refine ⟨by simp, ?_⟩
  rw [Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]
