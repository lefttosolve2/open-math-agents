import OMAStatements.S_mo_370366
import Mathlib

open OMA.S_mo_370366


theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h1, h2⟩
    let e0 : V ≃ₗ[K] V := LinearEquiv.ofLinear f g (LinearMap.ext h2) (LinearMap.ext h1)
    exact ⟨e0, LinearEquiv.refl K V, fun x => rfl, fun x => h2 x⟩
  · rintro ⟨e0, e1, h1, h2⟩
    constructor
    · intro x
      apply e0.injective
      rw [h2, h1]
    · intro x
      apply e1.injective
      rw [h1, h2]
