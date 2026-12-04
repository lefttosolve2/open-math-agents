import OMAStatements.S_mo_405775

namespace D8Enriched
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory
universe u v u' v'

lemma precomp (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (C : Type u') [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight]
  simp only [leftUnitor_inv_comp_tensorHom_assoc, Category.assoc]

def postEquiv (V : Type u) [Category.{v} V] (I A B : V) (j : A ≅ B) :
    (I ⟶ A) ≃ (I ⟶ B) where
  toFun f := f ≫ j.hom
  invFun f := f ≫ j.inv
  left_inv f := by simp [Category.assoc]
  right_inv f := by simp [Category.assoc]

lemma whole : ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (C : Type u') [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    (P : Cᵒᵖ ⥤ V) (L : C)
    (i : (eHomFunctor V C).flip.obj L ≅ P),
    let F := P ⋙ coyoneda.obj (op (𝟙_ V))
    Nonempty (IsTerminal (op (F.elementsMk (op L)
      (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L))))) := by
  intro V _ _ C _ _ P L i
  let F := P ⋙ coyoneda.obj (op (𝟙_ V))
  let R : F.RepresentableBy L :=
    { homEquiv := fun {X} => (eHomEquiv V).trans
        (postEquiv V (𝟙_ V) (X ⟶[V] L) (P.obj (op X)) (i.app (op X)))
      homEquiv_comp := by
        intro X X' f g
        change eHomEquiv V (f ≫ g) ≫ i.hom.app (op X) =
          (eHomEquiv V g ≫ i.hom.app (op X')) ≫ P.map f.op
        have hn := i.hom.naturality f.op
        change eHomWhiskerRight V f L ≫ i.hom.app (op X) =
          i.hom.app (op X') ≫ P.map f.op at hn
        calc
          _ = (eHomEquiv V g ≫ eHomWhiskerRight V f L) ≫ i.hom.app (op X) :=
            congrArg (fun t => t ≫ i.hom.app (op X)) (precomp V C f g)
          _ = eHomEquiv V g ≫ (eHomWhiskerRight V f L ≫ i.hom.app (op X)) :=
            Category.assoc _ _ _
          _ = eHomEquiv V g ≫ (i.hom.app (op X') ≫ P.map f.op) :=
            congrArg (fun t => eHomEquiv V g ≫ t) hn
          _ = _ := (Category.assoc _ _ _).symm }
  exact ⟨(Functor.Elements.isInitialOfRepresentableBy R).op⟩
end D8Enriched

theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  exact D8Enriched.whole
