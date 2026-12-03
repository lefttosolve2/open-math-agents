import OMAStatements.S_mo_344571
import Mathlib

namespace OMA.MO344571
open CategoryTheory MonoidalCategory Limits

lemma no_equiv (B : Type) [Ring B] (e : FGModuleCat.{0} (ZMod 2) ≌ ModuleCat.{0} B) : False := by
  let X : FGModuleCat.{0} (ZMod 2) := FGModuleCat.of (ZMod 2) (ZMod 2)
  have hD : HasColimitsOfShape (Discrete ℕ) (FGModuleCat.{0} (ZMod 2)) :=
    Adjunction.hasColimitsOfShape_of_equivalence e.functor
  have : HasCoproduct (fun _ : ℕ => X) := hD.has_colimit (Discrete.functor fun _ => X)
  let G := forget₂ (FGModuleCat.{0} (ZMod 2)) (ModuleCat (ZMod 2))
  let φ : (ℕ → (X ⟶ X)) → (∐ (fun _ : ℕ => X) ⟶ X) := fun f => Sigma.desc f
  have hφ : Function.Injective φ := by
    intro f g hfg
    funext n
    have := congrArg (fun h => Sigma.ι (fun _ : ℕ => X) n ≫ h) hfg
    simpa [φ] using this
  have hfin : ∀ Y Z : FGModuleCat.{0} (ZMod 2), Finite (Y ⟶ Z) := by
    intro Y Z
    have : Module.Finite (ZMod 2) (G.obj Y) := Y.2
    have : Module.Finite (ZMod 2) (G.obj Z) := Z.2
    have : Finite (G.obj Y →ₗ[ZMod 2] G.obj Z) := Module.finite_of_finite (ZMod 2)
    refine Finite.of_injective (fun h => (G.map h).hom) ?_
    intro a b hab
    apply G.map_injective
    exact ModuleCat.hom_ext hab
  have := hfin (∐ (fun _ : ℕ => X)) X
  have : Nontrivial (X ⟶ X) := by
    refine ⟨⟨0, 𝟙 X, fun h0 => ?_⟩⟩
    have h1 := congrArg (fun h => (G.map h).hom (show G.obj X from (1 : ZMod 2))) h0
    simp [G, X] at h1
    exact (by decide : (0 : ZMod 2) ≠ 1) h1
  have : Infinite (ℕ → (X ⟶ X)) := inferInstance
  have : Finite (ℕ → (X ⟶ X)) := Finite.of_injective φ hφ
  exact not_finite (ℕ → (X ⟶ X))

end OMA.MO344571

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344571.main) := by
  intro h
  letI : CategoryTheory.RigidCategory (FGModuleCat.{0} (ZMod 2)) :=
    CategoryTheory.BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨B, _, _, _, e, _⟩ := h (ZMod 2) (FGModuleCat.{0} (ZMod 2))
    (CategoryTheory.forget₂ (FGModuleCat.{0} (ZMod 2)) (ModuleCat (ZMod 2))) (fun X => ⟨X.2, Module.Projective.of_free⟩)
  exact OMA.MO344571.no_equiv B e
