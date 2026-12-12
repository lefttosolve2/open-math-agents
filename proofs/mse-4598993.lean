import OMAStatements.S_mse_4598993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4598993.main := by
  intro K V _ _ _ T
  have hle : LinearMap.ker T ≤ LinearMap.ker (T ∘ₗ T) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [LinearMap.comp_apply, hv, map_zero]
  refine ⟨hle, ?_, ?_⟩
  · intro h
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨hvk, hvr⟩ := Submodule.mem_inf.mp hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hvr
    have hw : w ∈ LinearMap.ker (T ∘ₗ T) := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact LinearMap.mem_ker.mp hvk
    rw [← h, LinearMap.mem_ker] at hw
    rw [hw]
    exact Submodule.zero_mem _
  · intro h
    apply le_antisymm hle
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at hv
    have hm : T v ∈ LinearMap.ker T ⊓ LinearMap.range T :=
      Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr hv, LinearMap.mem_range_self T v⟩
    rw [h, Submodule.mem_bot] at hm
    exact LinearMap.mem_ker.mpr hm
