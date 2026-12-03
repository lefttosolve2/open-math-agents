import OMAStatements.S_mo_313306

namespace OMA.P_mo_313306
open OMA.S_mo_313306

theorem solution : ∃ d : Plane →ₗ[ℚ] Plane,
    (d (1,0)).1 ≠ 0 ∧ (d (1,0)).2 ≠ 0 ∧
    (d (0,1)).1 ≠ 0 ∧ (d (0,1)).2 ≠ 0 ∧
    0 < Module.finrank ℚ (LinearMap.range d ⊓ axis : Submodule ℚ Plane) ∧
    Module.finrank ℚ (Plane ⧸ LinearMap.range d) < Module.finrank ℚ axis := by
  let d : Plane →ₗ[ℚ] Plane :=
    (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ).prod (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)
  have hsurj : LinearMap.range d = ⊤ := by
    rw [eq_top_iff]
    intro p _
    refine ⟨((p.1 + p.2) / 2, (p.1 - p.2) / 2), ?_⟩
    ext <;> dsimp only [d] <;> simp <;> ring
  have haxis : Module.finrank ℚ axis = 1 := by
    let e : axis ≃ₗ[ℚ] ℚ := {
      toFun := fun x => x.val.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun q => ⟨(q, 0), rfl⟩
      left_inv := fun ⟨⟨a, b⟩, hb⟩ => by
        have : b = 0 := hb
        subst this
        rfl
      right_inv := fun _ => rfl
    }
    rw [e.finrank_eq, Module.finrank_self]
  refine ⟨d, by dsimp [d]; norm_num, by dsimp [d]; norm_num,
    by dsimp [d]; norm_num, by dsimp [d]; norm_num, ?_, ?_⟩
  · rw [hsurj, top_inf_eq, haxis]
    omega
  · rw [hsurj, haxis]
    have : Subsingleton (Plane ⧸ (⊤ : Submodule ℚ Plane)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Module.finrank_zero_of_subsingleton]
    omega

end OMA.P_mo_313306

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := OMA.P_mo_313306.solution
