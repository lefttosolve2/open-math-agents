import OMAStatements.S_mo_370366

namespace OMA.P_mo_370366

open OMA.S_mo_370366

theorem solution : ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (f g : V →ₗ[K] V),
    ((∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x)) ↔
    (∃ e₀ e₁ : V ≃ₗ[K] V, (∀ x, e₁ (f x) = e₀ x) ∧
      (∀ x, e₀ (g x) = e₁ x)) := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨hgf, hfg⟩
    refine ⟨LinearEquiv.ofLinear f g (LinearMap.ext hfg) (LinearMap.ext hgf),
      LinearEquiv.refl K V, fun x => rfl, fun x => ?_⟩
    exact hfg x
  · rintro ⟨e₀, e₁, hf, hg⟩
    constructor
    · intro x
      apply e₀.injective
      rw [hg, hf]
    · intro x
      apply e₁.injective
      rw [hf, hg]

end OMA.P_mo_370366

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := OMA.P_mo_370366.solution
