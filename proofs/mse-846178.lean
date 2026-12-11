import OMAStatements.S_mse_846178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_846178.main := by
  intro K V _ _ _ f
  constructor
  · intro h
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range] at hv
    obtain ⟨hv1, w, rfl⟩ := hv
    have hw : w ∈ LinearMap.ker (f ∘ₗ f) := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact hv1
    rw [← h, LinearMap.mem_ker] at hw
    rw [Submodule.mem_bot]
    exact hw
  · intro h
    apply le_antisymm
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [LinearMap.comp_apply, hv, map_zero]
    · intro v hv
      rw [LinearMap.mem_ker, LinearMap.comp_apply] at hv
      have h1 : f v ∈ LinearMap.ker f ⊓ LinearMap.range f :=
        Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr hv, LinearMap.mem_range_self f v⟩
      rw [h, Submodule.mem_bot] at h1
      exact LinearMap.mem_ker.mpr h1
