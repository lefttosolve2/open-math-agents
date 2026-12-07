import OMAStatements.S_mse_4676261
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4676261.main := by
  intro K V _ _ _ _ T h
  have hne : LinearMap.ker T ⊓ LinearMap.range T ≠ ⊥ := by
    intro e
    apply h
    rw [e]
    exact finrank_bot K V
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hvk, hvr⟩ := Submodule.mem_inf.mp hv
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hvr
  have hTT : T (T w) = 0 := LinearMap.mem_ker.mp hvk
  have hle : LinearMap.ker T ≤ LinearMap.ker (T ∘ₗ T) := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [LinearMap.comp_apply, hx, map_zero]
  have hlt : LinearMap.ker T < LinearMap.ker (T ∘ₗ T) := by
    refine lt_of_le_of_ne hle (fun e => hv0 ?_)
    have hw : w ∈ LinearMap.ker (T ∘ₗ T) := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      exact hTT
    rw [← e, LinearMap.mem_ker] at hw
    exact hw
  have h1 : 0 < Module.finrank K ↥(LinearMap.ker T) := by
    refine Nat.pos_of_ne_zero (fun e0 => hv0 ?_)
    have hb := Submodule.finrank_eq_zero.mp e0
    have hm : T w ∈ LinearMap.ker T := hvk
    rw [hb, Submodule.mem_bot] at hm
    exact hm
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  omega
