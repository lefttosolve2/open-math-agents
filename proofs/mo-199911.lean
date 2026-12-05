import OMAStatements.S_mo_199911

open OMA.S_mo_199911

namespace OMA.P_mo_199911

def H : Subgroup ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) where
  carrier := {g | ∀ x, (g x).2 = x.2}
  mul_mem' := by
    intro a b ha hb x
    show (a (b x)).2 = x.2
    rw [ha, hb]
  one_mem' := fun x => rfl
  inv_mem' := by
    intro a ha x
    exact (ha (a⁻¹ x)).symm.trans (congrArg Prod.snd (a.apply_symm_apply x))

theorem e1_mem (U : Submodule ℂ (ℂ × ℂ)) (hU : U ≠ ⊥) (hs : stableUnderShear U) :
    ((1 : ℂ), (0 : ℂ)) ∈ U := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff U).mp hU
  obtain ⟨a, b⟩ := x
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := fun h => hx0 (by rw [h]; rfl)
    have h3 := U.smul_mem a⁻¹ hx
    simpa [ha] using h3
  · have h1 := U.sub_mem (hs _ hx) hx
    have h2 : shear (a, b) - (a, b) = (b, 0) := by
      show ((a + b, b) : ℂ × ℂ) - (a, b) = (b, 0)
      ext <;> simp
    rw [h2] at h1
    have h3 := U.smul_mem b⁻¹ h1
    simpa [hb] using h3

end OMA.P_mo_199911

theorem OMA.solution : type_of% @OMA.S_mo_199911.main := by
  refine ⟨⟨LinearMap.ker (LinearMap.snd ℂ ℂ ℂ), ?_, ?_, ?_⟩, ?_⟩
  · intro h
    have h1 : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by simp
    rw [h] at h1
    simp at h1
  · intro h
    have h1 : ((0 : ℂ), (1 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by
      rw [h]; exact Submodule.mem_top
    simp at h1
  · intro g x hx
    have hle : Subgroup.zpowers shear ≤ OMA.P_mo_199911.H :=
      Subgroup.zpowers_le.mpr (fun x => rfl)
    rw [LinearMap.mem_ker] at hx ⊢
    show (g.val x).2 = 0
    rw [hle g.2 x]
    exact hx
  · intro U V hU hV sU sV hd
    have h1 := (Submodule.disjoint_def.mp hd) _ (OMA.P_mo_199911.e1_mem U hU sU)
      (OMA.P_mo_199911.e1_mem V hV sV)
    simp at h1
