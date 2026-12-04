import OMAStatements.S_mo_420003
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  have h : Module.finrank ℂ (Fin 2 → ℂ) < Module.finrank ℂ (Fin 3 → ℂ) := by
    simp [Module.finrank_fin_fun]
  have hk : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt h
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp hk
  exact ⟨v, hne, hv⟩
