import OMAStatements.S_mo_313306

namespace ZAux313306
open OMA.S_mo_313306

theorem sol : ∃ d : Plane →ₗ[ℚ] Plane,
    (d (1,0)).1 ≠ 0 ∧ (d (1,0)).2 ≠ 0 ∧
    (d (0,1)).1 ≠ 0 ∧ (d (0,1)).2 ≠ 0 ∧
    0 < Module.finrank ℚ (LinearMap.range d ⊓ axis : Submodule ℚ Plane) ∧
    Module.finrank ℚ (Plane ⧸ LinearMap.range d) < Module.finrank ℚ axis := by
  let d : Plane →ₗ[ℚ] Plane :=
    (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod
      (LinearMap.fst ℚ ℚ ℚ + (2:ℚ) • LinearMap.snd ℚ ℚ ℚ)
  have hr : LinearMap.range d = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro p
    refine ⟨(2 * p.1 - p.2, p.2 - p.1), ?_⟩
    ext <;> simp [d] <;> ring
  have hax : 0 < Module.finrank ℚ axis := by
    have : ((1:ℚ), (0:ℚ)) ∈ axis := by simp [axis]
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨(1,0), this⟩, by simp⟩
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [d]
  · simp [d]
  · simp [d]
  · simp [d]
  · rw [hr, top_inf_eq]; exact hax
  · rw [hr]
    have : Module.finrank ℚ (Plane ⧸ (⊤ : Submodule ℚ Plane)) = 0 := by
      apply Module.finrank_zero_of_subsingleton
    rw [this]; exact hax

end ZAux313306

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := ZAux313306.sol
