import OMAStatements.S_mo_244741

-- Crux: (-1 : OMA.S_mo_244741.SL2Z) ∉ CongruenceSubgroup.Gamma 3.

open OMA.S_mo_244741

theorem OMA.solution : type_of% @OMA.S_mo_244741.main := by
  have hLevelThree : (-1 : SL2Z) ∉ CongruenceSubgroup.Gamma 3 := by
    intro h
    have hEntry := (CongruenceSubgroup.Gamma_mem.mp h).1
    change ((-1 : ℤ) : ZMod 3) = 1 at hEntry
    exact (by decide : ((-1 : ℤ) : ZMod 3) ≠ 1) hEntry
  have hCenter : (-1 : SL2Z) ∈ Subgroup.center SL2Z := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    change g.1 * -(1 : Matrix (Fin 2) (Fin 2) ℤ) = -(1 : Matrix (Fin 2) (Fin 2) ℤ) * g.1
    simp
  let Γ₂ := CongruenceSubgroup.Gamma 3
  let Γ₁ := Γ₂ ⊔ Subgroup.center SL2Z
  have hNegOne : (-1 : SL2Z) ∈ Γ₁ :=
    (show Subgroup.center SL2Z ≤ Γ₁ from le_sup_right) hCenter
  refine ⟨Γ₁, Γ₂, Subgroup.finiteIndex_of_le (show Γ₂ ≤ Γ₁ from le_sup_left),
    inferInstance, ?_, hNegOne, hLevelThree, ?_⟩
  · let q := QuotientGroup.mk' (Subgroup.center SL2Z)
    have hMapCenter : (Subgroup.center SL2Z).map q = ⊥ :=
      (Subgroup.map_eq_bot_iff _).2 (by rw [QuotientGroup.ker_mk'])
    change (Γ₂ ⊔ Subgroup.center SL2Z).map q = Γ₂.map q
    rw [Subgroup.map_sup, hMapCenter, sup_bot_eq]
  · intro g hEq
    have hConj : (MulAut.conj g).toMonoidHom (-1 : SL2Z) = -1 := by
      change g * (-1 : SL2Z) * g⁻¹ = -1
      rw [Subgroup.mem_center_iff.mp hCenter g]
      simp
    apply hLevelThree
    change (-1 : SL2Z) ∈ Γ₂
    rw [← hEq]
    exact ⟨-1, hNegOne, hConj⟩
