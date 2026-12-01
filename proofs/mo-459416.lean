import OMAStatements.S_mo_459416

open CategoryTheory OMA.S_mo_459416

universe u v

section

variable {A : Type u} [CommRing A] {R : Type v} [CommMonoid R] (α : R →* A)

private def alphaDerivations (U : ModuleCat.{u} A) : Submodule A (A → U) where
  carrier := {D | IsAlphaDer α D}
  zero_mem' := by
    change IsAlphaDer α (0 : A → U)
    exact ⟨fun _ => rfl, fun _ _ => by simp⟩
  add_mem' := by
    intro D E hD hE
    change IsAlphaDer α D at hD
    change IsAlphaDer α E at hE
    change IsAlphaDer α (D + E)
    refine ⟨fun r => by simp [hD.1 r, hE.1 r], fun a b => ?_⟩
    simp only [Pi.add_apply, hD.2 a b, hE.2 a b, smul_add]
    exact add_add_add_comm _ _ _ _
  smul_mem' := by
    intro c D hD
    change IsAlphaDer α D at hD
    change IsAlphaDer α (c • D)
    refine ⟨fun r => by simp [hD.1 r], fun a b => ?_⟩
    simp only [Pi.smul_apply, hD.2 a b, smul_add]
    rw [smul_comm c a, smul_comm c b]

/-- Linear postcomposition restricts to the submodules of derivations. -/
private def alphaDerivationFunctor : ModuleCat.{u} A ⥤ ModuleCat.{u} A where
  obj U := ModuleCat.of A (alphaDerivations α U)
  map {U V} f := ModuleCat.ofHom
    (((f.hom.compLeft A).comp (alphaDerivations α U).subtype).codRestrict
      (alphaDerivations α V) (by
        intro D
        have hD : IsAlphaDer α (D : A → U) := D.property
        change IsAlphaDer α (f.hom ∘ (D : A → U))
        refine ⟨fun r => ?_, fun a b => ?_⟩
        · rw [Function.comp_apply, hD.1 r, map_zero]
        · simp only [Function.comp_apply, hD.2 a b, map_add, map_smul]))
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro D
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro D
    rfl

end

theorem OMA.solution : type_of% @OMA.S_mo_459416.main := by
  intro A _ R _ α
  refine ⟨alphaDerivationFunctor α, fun U => (alphaDerivations α U).subtype, ?_, ?_, ?_⟩
  · intro U
    exact (alphaDerivations α U).subtype_injective
  · intro U
    ext D
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hD
      exact ⟨⟨D, hD⟩, rfl⟩
  · intros
    rfl
