import OMAStatements.S_mo_370366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨hgf, hfg⟩
    refine ⟨LinearEquiv.ofLinear f g (LinearMap.ext hfg) (LinearMap.ext hgf),
      LinearEquiv.refl K V, ?_, ?_⟩
    · intro x
      rfl
    · intro x
      exact hfg x
  · rintro ⟨e₀, e₁, h1, h2⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · apply e₀.injective
      rw [h2, h1]
    · apply e₁.injective
      rw [h1, h2]
