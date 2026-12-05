import Mathlib
/-! # Functors preserving Γ-colimits are coreflective?
https://mathoverflow.net/questions/295021

The pointed-endofunctor question.
-/
namespace OMA.S_mo_295021
open CategoryTheory CategoryTheory.Limits
universe u
structure Test (C : Type u) [SmallCategory C] where
  J : Type u
  [cat : SmallCategory J]
  diagram : J ⥤ C
  cone : Cocone diagram
  colim : IsColimit cone

def Models {C : Type u} [SmallCategory C] (Γ : Set (Test C)) (F : C ⥤ Type u) : Prop :=
  ∀ t ∈ Γ, letI := t.cat; Nonempty (IsColimit (F.mapCocone t.cone))

theorem main : ∀ (C : Type u) [SmallCategory C] (Γ : Set (Test C)),
    ∃ (T : (C ⥤ Type u) ⥤ (C ⥤ Type u)) (η : 𝟭 _ ⟶ T),
      ∀ F, IsIso (η.app F) ↔ Models Γ F := by sorry
end OMA.S_mo_295021
