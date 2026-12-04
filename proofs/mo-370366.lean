import OMAStatements.S_mo_370366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨LinearEquiv.refl K V,
      LinearEquiv.ofLinear g f (LinearMap.ext fun x => h1 x) (LinearMap.ext fun x => h2 x),
      ?_, ?_⟩
    · intro x
      simp [h1 x]
    · intro x
      simp
  · rintro ⟨e₀, e₁, h1, h2⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · apply e₀.injective
      rw [h2, h1]
    · apply e₁.injective
      rw [h1, h2]
