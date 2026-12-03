import OMAStatements.S_mo_420003

namespace OMA.P_mo_420003

open OMA.S_mo_420003

theorem solution : ∀ F : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ),
    ∃ v, v ≠ 0 ∧ F v = 0 := by
  intro F
  have hrk := LinearMap.finrank_range_add_finrank_ker F
  have hdom : Module.finrank ℂ (Fin 3 → ℂ) = 3 := by simp
  have hcod : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
  have hrg : Module.finrank ℂ (LinearMap.range F) ≤ 2 := by
    have hle : Module.finrank ℂ (LinearMap.range F) ≤ Module.finrank ℂ (Fin 2 → ℂ) :=
      Submodule.finrank_le (LinearMap.range F)
    omega
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker F) := by omega
  have hne_bot : LinearMap.ker F ≠ ⊥ := by
    intro h
    rw [h] at hker_pos
    simp at hker_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

end OMA.P_mo_420003

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := OMA.P_mo_420003.solution
