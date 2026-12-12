import OMAStatements.S_mse_2833753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2833753.main := by
  intro K V _ _ _ _ f hf hn
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    intro x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    rw [LinearMap.mem_ker]
    have := LinearMap.congr_fun hf y
    simpa using this
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
