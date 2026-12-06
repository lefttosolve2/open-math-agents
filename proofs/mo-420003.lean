import OMAStatements.S_mo_420003
import Mathlib

/-!
A linear map from a 3-dimensional space to a 2-dimensional space has a nonzero kernel by
rank-nullity, so it kills some nonzero vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  have hk : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨v, hv0, hv⟩
