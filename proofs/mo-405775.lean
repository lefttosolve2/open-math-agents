import OMAStatements.S_mo_405775

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i
  let F := P ⋙ coyoneda.obj (op (𝟙_ V))
  let R : F.RepresentableBy L :=
    { homEquiv := fun {X} =>
        (eHomEquiv V).trans (((coyoneda.obj (op (𝟙_ V))).mapIso (i.app (op X))).toEquiv)
      homEquiv_comp := by
        intro X Y f g
        change eHomEquiv V (f ≫ g) ≫ i.hom.app (op X) =
          (eHomEquiv V g ≫ i.hom.app (op Y)) ≫ P.map f.op
        have hf : eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f L := by
          rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc]
          simp [tensorHom_def', Category.assoc]
        have hn : eHomWhiskerRight V f L ≫ i.hom.app (op X) =
            i.hom.app (op Y) ≫ P.map f.op := i.hom.naturality f.op
        let iX : (X ⟶[V] L) ⟶ P.obj (op X) := i.hom.app (op X)
        let iY : (Y ⟶[V] L) ⟶ P.obj (op Y) := i.hom.app (op Y)
        calc
          _ = (eHomEquiv V g ≫ eHomWhiskerRight V f L) ≫ iX :=
            congrArg (· ≫ iX) hf
          _ = eHomEquiv V g ≫ (eHomWhiskerRight V f L ≫ iX) := Category.assoc _ _ _
          _ = eHomEquiv V g ≫ (iY ≫ P.map f.op) := congrArg (eHomEquiv V g ≫ ·) hn
          _ = _ := (Category.assoc (eHomEquiv V g) iY (P.map f.op)).symm }
  exact ⟨(CategoryTheory.Functor.Elements.isInitialOfRepresentableBy R).op⟩
