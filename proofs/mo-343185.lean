import OMAStatements.S_mo_343185
import Mathlib.Tactic

namespace OMA.P_mo_343185

open CategoryTheory CategoryTheory.Bicategory
open scoped Bicategory

universe w v u

lemma main_proof : type_of% @OMA.S_mo_343185.main := by
  intro B _ X Y f g eta eps
  have hαL : (⊗𝟙 : (f ≫ g) ≫ f ≅ f ≫ (g ≫ f)).hom = (α_ f g f).hom := by
    bicategory
  have hαR : (⊗𝟙 : g ≫ (f ≫ g) ≅ (g ≫ f) ≫ g).hom = (α_ g f g).inv := by
    bicategory
  constructor
  · rintro ⟨A, rfl, rfl⟩
    constructor
    · have hl := A.left_triangle
      simp only [Bicategory.leftZigzag, bicategoricalComp, hαL] at hl
      calc (λ_ f).inv ≫ (A.unit ▷ f) ≫ (α_ f g f).hom ≫ (f ◁ A.counit) ≫ (ρ_ f).hom
          = (λ_ f).inv ≫ (((A.unit ▷ f) ≫ (α_ f g f).hom ≫ (f ◁ A.counit)) ≫ (ρ_ f).hom) := by
              simp [Category.assoc]
        _ = (λ_ f).inv ≫ (((λ_ f).hom ≫ (ρ_ f).inv) ≫ (ρ_ f).hom) := by rw [hl]
        _ = 𝟙 f := by simp [Category.assoc]
    · have hr := A.right_triangle
      simp only [Bicategory.rightZigzag, bicategoricalComp, hαR] at hr
      calc (ρ_ g).inv ≫ (g ◁ A.unit) ≫ (α_ g f g).inv ≫ (A.counit ▷ g) ≫ (λ_ g).hom
          = (ρ_ g).inv ≫ (((g ◁ A.unit) ≫ (α_ g f g).inv ≫ (A.counit ▷ g)) ≫ (λ_ g).hom) := by
              simp [Category.assoc]
        _ = (ρ_ g).inv ≫ (((ρ_ g).hom ≫ (λ_ g).inv) ≫ (λ_ g).hom) := by rw [hr]
        _ = 𝟙 g := by simp [Category.assoc]
  · rintro ⟨hl, hr⟩
    refine ⟨{
      unit := eta
      counit := eps
      left_triangle := ?_
      right_triangle := ?_
    }, rfl, rfl⟩
    · simp only [Bicategory.leftZigzag, bicategoricalComp, hαL]
      calc (eta ▷ f) ≫ (α_ f g f).hom ≫ (f ◁ eps)
          = (λ_ f).hom ≫ ((λ_ f).inv ≫ (eta ▷ f) ≫ (α_ f g f).hom ≫ (f ◁ eps) ≫ (ρ_ f).hom) ≫ (ρ_ f).inv := by
              simp [Category.assoc]
        _ = (λ_ f).hom ≫ 𝟙 f ≫ (ρ_ f).inv := by rw [hl]
        _ = (λ_ f).hom ≫ (ρ_ f).inv := by simp
    · simp only [Bicategory.rightZigzag, bicategoricalComp, hαR]
      calc (g ◁ eta) ≫ (α_ g f g).inv ≫ (eps ▷ g)
          = (ρ_ g).hom ≫ ((ρ_ g).inv ≫ (g ◁ eta) ≫ (α_ g f g).inv ≫ (eps ▷ g) ≫ (λ_ g).hom) ≫ (λ_ g).inv := by
              simp [Category.assoc]
        _ = (ρ_ g).hom ≫ 𝟙 g ≫ (λ_ g).inv := by rw [hr]
        _ = (ρ_ g).hom ≫ (λ_ g).inv := by simp

end OMA.P_mo_343185

theorem OMA.solution : type_of% @OMA.S_mo_343185.main :=
  OMA.P_mo_343185.main_proof
