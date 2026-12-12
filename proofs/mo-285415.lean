import OMAStatements.S_mo_285415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285415.main := by
  intro k _ L _ _ M _ _ _ G _ φ hφ hS hex
  have uniq : ∀ (g : G) (T T' : M ≃ₗ[k] M), OMA.S_mo_285415.Intertwines φ g T →
      OMA.S_mo_285415.Intertwines φ g T' →
      (QuotientGroup.mk T : (M ≃ₗ[k] M) ⧸ OMA.S_mo_285415.scalarSubgroup k M)
        = QuotientGroup.mk T' := by
    intro g T T' hT hT'
    rw [QuotientGroup.eq]
    apply hS
    have h1 : ∀ Y n, T' ⁅Y, n⁆ = ⁅φ g Y, T' n⁆ := by
      intro Y n
      have := hT' (φ g Y) n
      rwa [LieEquiv.symm_apply_apply] at this
    have h2 : ∀ Y n, T ⁅Y, n⁆ = ⁅φ g Y, T n⁆ := by
      intro Y n
      have := hT (φ g Y) n
      rwa [LieEquiv.symm_apply_apply] at this
    have h3 : ∀ Y n, T.symm ⁅φ g Y, n⁆ = ⁅Y, T.symm n⁆ := by
      intro Y n
      apply T.injective
      rw [LinearEquiv.apply_symm_apply, h2 Y (T.symm n), LinearEquiv.apply_symm_apply]
    intro Y m
    change T.symm (T' ⁅Y, m⁆) = ⁅Y, T.symm (T' m)⁆
    rw [h1, h3]
  have clos : ∀ (g h : G) (T S : M ≃ₗ[k] M), OMA.S_mo_285415.Intertwines φ g T →
      OMA.S_mo_285415.Intertwines φ h S → OMA.S_mo_285415.Intertwines φ (g * h) (T * S) := by
    intro g h T S hT hS' X m
    change T (S ⁅(φ (g * h)).symm X, m⁆) = ⁅X, T (S m)⁆
    have e : (φ (g * h)).symm X = (φ h).symm ((φ g).symm X) := by
      calc (φ (g * h)).symm X
          = (φ (g * h)).symm ((φ (g * h)) ((φ h).symm ((φ g).symm X))) := by
            rw [hφ, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]
        _ = (φ h).symm ((φ g).symm X) := LieEquiv.symm_apply_apply _ _
    rw [e, hS', hT]
  choose Tg hTg using hex
  refine ⟨MonoidHom.mk' (fun g => (QuotientGroup.mk (Tg g) :
      (M ≃ₗ[k] M) ⧸ OMA.S_mo_285415.scalarSubgroup k M)) ?_, ?_⟩
  · intro g h
    rw [← QuotientGroup.mk_mul]
    exact uniq (g * h) _ _ (hTg (g * h)) (clos g h _ _ (hTg g) (hTg h))
  · intro g T hT
    exact uniq g _ _ (hTg g) hT
