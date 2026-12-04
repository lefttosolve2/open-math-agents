import OMAStatements.S_mo_352712

/-! Independent component/compatible-family/end construction.
Source: JeCl, MO352712; statement @harryxo PR139410.
Generic end and multiequalizer ingredients: Joël Riou and Mathlib contributors.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace D8End

universe d8u d8v d8w

variable {J : Type d8u} [Category.{d8v} J]

lemma point_ext {D : Jᵒᵖ ⥤ J ⥤ Type d8w} [HasEnd D]
    {x y : end_ D} (h : ∀ j, end_.π D j x = end_.π D j y) : x = y := by
  let cx : end_ D ⟶ end_ D := TypeCat.ofHom (fun _ => x)
  let cy : end_ D ⟶ end_ D := TypeCat.ofHom (fun _ => y)
  have hh : cx = cy := by
    apply end_.hom_ext
    intro j
    ext z
    exact h j
  exact ConcreteCategory.congr_hom hh x

abbrev constDiagram (F : J ⥤ Type d8w) : Jᵒᵖ ⥤ J ⥤ Type d8w :=
  (Functor.const Jᵒᵖ).obj F

def constantMaps (F : J ⥤ Type d8w) (s : F.sections) :
    ∀ j, PUnit ⟶ ((constDiagram F).obj (op j)).obj j :=
  fun j => TypeCat.ofHom (fun _ => s.val j)

lemma constantMaps_condition (F : J ⥤ Type d8w) (s : F.sections)
    {i j : J} (f : i ⟶ j) :
    constantMaps F s i ≫ ((constDiagram F).obj (op i)).map f =
      constantMaps F s j ≫ ((constDiagram F).map f.op).app j := by
  ext z
  exact s.property f

noncomputable def fromSection (F : J ⥤ Type d8w) [HasEnd (constDiagram F)]
    (s : F.sections) : end_ (constDiagram F) :=
  end_.lift (constantMaps F s) (fun {i j} f => constantMaps_condition F s f) PUnit.unit

lemma fromSection_pi (F : J ⥤ Type d8w) [HasEnd (constDiagram F)]
    (s : F.sections) (j : J) : end_.π (constDiagram F) j (fromSection F s) = s.val j := by
  unfold fromSection
  exact ConcreteCategory.congr_hom (end_.lift_π (constantMaps F s)
    (fun {i j} f => constantMaps_condition F s f) j) PUnit.unit

noncomputable def toSection (F : J ⥤ Type d8w) [HasEnd (constDiagram F)]
    (x : end_ (constDiagram F)) : F.sections :=
  ⟨fun j => end_.π (constDiagram F) j x, fun {i j} f =>
    ConcreteCategory.congr_hom (end_.condition (constDiagram F) f) x⟩

noncomputable def equiv (F : J ⥤ Type d8w) [HasEnd (constDiagram F)] :
    F.sections ≃ end_ (constDiagram F) where
  toFun := fromSection F
  invFun := toSection F
  left_inv s := by
    apply Subtype.ext
    funext j
    exact fromSection_pi F s j
  right_inv x := by
    apply point_ext
    intro j
    exact fromSection_pi F (toSection F x) j

end D8End

namespace D8Modification

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Bicategory
open scoped Pseudofunctor.StrongTrans

universe d8c d8v d8w d8d d8V d8W

variable {C : Type d8c} [Bicategory.{d8w, d8v} C]
variable {D : Type d8d} [Bicategory.{d8W, d8V} D]
variable {F G : Pseudofunctor C D}

noncomputable def componentEquiv (a b : F ⟶ G) :
    StrongTrans.Modification a b ≃ (OMA.S_mo_352712.cells a b).sections where
  toFun m := {
    val := fun X => ULift.up (m.app X)
    property := by
      intro r
      apply ULift.ext
      exact (m.naturality r.2.2).symm }
  invFun s := {
    app := fun X => (s.val X).down
    naturality := by
      intro X Y f
      have h := congrArg ULift.down (s.property ⟨X, Y, f⟩)
      exact h.symm }
  left_inv m := by
    ext X
    rfl
  right_inv s := by
    ext X
    rfl

noncomputable def equiv (a b : F ⟶ G) :
    StrongTrans.Modification a b ≃ end_ (OMA.S_mo_352712.endDiagram a b) :=
  (componentEquiv a b).trans <|
    (OMA.S_mo_352712.cells a b).sectionsEquiv.trans <|
      D8End.equiv (OMA.S_mo_352712.cells a b).multicospan

lemma equiv_pi (a b : F ⟶ G) (m : StrongTrans.Modification a b) (X : C) :
    end_.π (OMA.S_mo_352712.endDiagram a b) (WalkingMulticospan.left X) (equiv a b m) =
      ULift.up (m.app X) := by
  exact D8End.fromSection_pi (OMA.S_mo_352712.cells a b).multicospan
    ((OMA.S_mo_352712.cells a b).sectionsEquiv (componentEquiv a b m))
    (WalkingMulticospan.left X)

end D8Modification

theorem OMA.solution : type_of% @OMA.S_mo_352712.main := by
  intro C _ D _ F G a b
  exact ⟨D8Modification.equiv a b, D8Modification.equiv_pi a b⟩
