import OMAStatements.S_mo_370366
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨LinearEquiv.refl K V,
      LinearEquiv.ofLinear g f (LinearMap.ext h1) (LinearMap.ext h2),
      fun x => h1 x, fun x => rfl⟩
  · rintro ⟨e₀, e₁, h1, h2⟩
    exact ⟨fun x => e₀.injective (by rw [h2, h1]), fun x => e₁.injective (by rw [h1, h2])⟩
