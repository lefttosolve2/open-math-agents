import OMAStatements.S_mo_75175
import Mathlib

/-! Proof. Maps `A ⟶ ᘁZ` are determined by their composite `Z ◁ f ≫ ε` (Frobenius reciprocity,
`tensorLeftHomEquiv`). Testing both sides against `ε` for `Z = (W ⊗ V) ⊗ U` and unfolding the
defining property of `J` three times, both sides become the same nested evaluation
`ε_U`, then `ε_V`, then `ε_W`, up to coherence (`monoidal`). -/

open CategoryTheory MonoidalCategory
universe v u

namespace OMA.P75175
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]

lemma inj {Z A : C} (f g : A ⟶ ᘁZ) (h : Z ◁ f ≫ ε_ _ _ = Z ◁ g ≫ ε_ _ _) : f = g := by
  have := congrArg (tensorLeftHomEquiv _ (ᘁZ) Z _) h
  simpa using this

theorem main' (J : ∀ X Y : C, (ᘁX : C) ⊗ (ᘁY : C) ⟶ (ᘁ(Y ⊗ X) : C))
      (hJ : ∀ X Y : C,
        (Y ⊗ X) ◁ J X Y ≫ ε_ (ᘁ(Y ⊗ X) : C) (Y ⊗ X) =
          (α_ Y X ((ᘁX : C) ⊗ (ᘁY : C))).hom ≫ Y ◁ (α_ X (ᘁX : C) (ᘁY : C)).inv ≫
            Y ◁ (ε_ (ᘁX : C) X ▷ (ᘁY : C)) ≫ Y ◁ (λ_ (ᘁY : C)).hom ≫ ε_ (ᘁY : C) Y)
      (U V W : C) :
        (α_ (ᘁU : C) (ᘁV : C) (ᘁW : C)).hom ≫ (ᘁU : C) ◁ J V W ≫ J U (W ⊗ V) =
          J U V ▷ (ᘁW : C) ≫ J (V ⊗ U) W ≫ leftAdjointMate (α_ W V U).hom := by
  apply inj
  calc _ = 𝟙 _ ⊗≫ (W ⊗ V) ◁ ((U ⊗ (ᘁU : C)) ◁ J V W ≫ ε_ (ᘁU : C) U ▷ (ᘁ(W ⊗ V) : C)) ⊗≫
          ε_ (ᘁ(W ⊗ V) : C) (W ⊗ V) := by
        rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, hJ]
        monoidal
    _ = 𝟙 _ ⊗≫ (W ⊗ V) ◁ ε_ (ᘁU : C) U ▷ ((ᘁV : C) ⊗ (ᘁW : C)) ⊗≫
          ((W ⊗ V) ◁ J V W ≫ ε_ (ᘁ(W ⊗ V) : C) (W ⊗ V)) := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ V ◁ ε_ (ᘁU : C) U ▷ (ᘁV : C) ▷ (ᘁW : C) ⊗≫ W ◁ ε_ (ᘁV : C) V ▷ (ᘁW : C) ⊗≫
          ε_ (ᘁW : C) W := by
        rw [hJ]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ (((V ⊗ U) ◁ J U V ≫ ε_ (ᘁ(V ⊗ U) : C) (V ⊗ U)) ▷ (ᘁW : C)) ⊗≫
          ε_ (ᘁW : C) W := by
        rw [hJ]; monoidal
    _ = 𝟙 _ ⊗≫ ((W ⊗ (V ⊗ U)) ◁ (J U V ▷ (ᘁW : C))) ⊗≫ W ◁ (ε_ (ᘁ(V ⊗ U) : C) (V ⊗ U) ▷ (ᘁW : C)) ⊗≫
          ε_ (ᘁW : C) W := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((W ⊗ (V ⊗ U)) ◁ (J U V ▷ (ᘁW : C))) ⊗≫
          ((W ⊗ (V ⊗ U)) ◁ J (V ⊗ U) W ≫ ε_ (ᘁ(W ⊗ (V ⊗ U)) : C) (W ⊗ (V ⊗ U))) := by
        rw [hJ]; monoidal
    _ = _ := by
        rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
          leftAdjointMate_comp_evaluation, whisker_exchange_assoc]
        monoidal
end OMA.P75175

open OMA.P75175 in
theorem OMA.solution : type_of% @OMA.S_mo_75175.main := by
  intro C _ _ _ J hJ U V W
  exact main' J hJ U V W
