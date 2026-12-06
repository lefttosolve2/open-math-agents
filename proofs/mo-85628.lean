import OMAStatements.S_mo_85628

open CategoryTheory

namespace OMA.S_mo_85628_Proof

private inductive One : Type where
  | star

private inductive Two : Type where
  | zero
  | one

private inductive TwoHom : Two → Two → Type where
  | id (x : Two) : TwoHom x x
  | arr : TwoHom .zero .one

private instance : SmallCategory One where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

private instance : ∀ x y : One, Subsingleton (x ⟶ y) :=
  fun _ _ => ⟨fun a b => by change Unit at a b; rfl⟩

private instance : SmallCategory Two where
  Hom := TwoHom
  id := TwoHom.id
  comp f g := match f, g with
    | .id _, h => h
    | h, .id _ => h
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private instance : ∀ x y : Two, Subsingleton (x ⟶ y) :=
  fun x y => ⟨fun a b => by change TwoHom x y at a b; cases a <;> cases b <;> rfl⟩

private def L : One ⥤ Two where
  obj _ := .zero
  map _ := TwoHom.id .zero

private def R : Two ⥤ One where
  obj _ := .star
  map _ := ()

private def R' : One ⥤ Two where
  obj _ := .one
  map _ := TwoHom.id .one

private def twoUnitOne (x : Two) : x ⟶ .one :=
  match x with
  | .zero => TwoHom.arr
  | .one => TwoHom.id .one

private def adjLR : L ⊣ R :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun _ => ()
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit :=
        { app := fun x => match x with
            | .zero => TwoHom.id .zero
            | .one => TwoHom.arr
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := by ext x; exact Subsingleton.elim _ _
      right_triangle := by ext x; exact Subsingleton.elim _ _ }

private def adjRR' : R ⊣ R' :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun x => twoUnitOne x
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit :=
        { app := fun _ => ()
          naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := by ext x; exact Subsingleton.elim _ _
      right_triangle := by ext x; exact Subsingleton.elim _ _ }

end OMA.S_mo_85628_Proof

/-- Disproof of the converse characterization of the essential image of a faithful left adjoint:
take `L : One ⥤ Two` sending the unique object to `0` in the walking arrow `0 → 1`, with
`R ⊣ R'` sending everything to `•` and `• ↦ 1`; then `L` is faithful, `R` is a left adjoint,
the counit `0 → 1` is an epimorphism (all hom-sets are subsingletons), yet `1` is not in the
essential image of `L`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85628.main) := by
  intro h
  have hL : OMA.S_mo_85628_Proof.L.Faithful :=
    ⟨fun {_ _ _ _ _} => Subsingleton.elim _ _⟩
  have hR : OMA.S_mo_85628_Proof.R.IsLeftAdjoint :=
    OMA.S_mo_85628_Proof.adjRR'.isLeftAdjoint
  have hepi : Epi (OMA.S_mo_85628_Proof.adjLR.counit.app .one) :=
    ⟨fun {z} g h _ => Subsingleton.elim g h⟩
  obtain ⟨c, ⟨e⟩⟩ := h OMA.S_mo_85628_Proof.One OMA.S_mo_85628_Proof.Two
    OMA.S_mo_85628_Proof.L OMA.S_mo_85628_Proof.R OMA.S_mo_85628_Proof.adjLR hL hR .one hepi
  have hinv : OMA.S_mo_85628_Proof.TwoHom .one .zero := e.inv
  cases hinv
