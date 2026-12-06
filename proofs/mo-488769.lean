import OMAStatements.S_mo_488769
import Mathlib

/-!
# Proof of mo-488769: Completeness and cocompleteness of the category of loops

Constructs all small limits via compatible families of carriers (`Types`-style sections with
pointwise unit and operations) and all small colimits as quotients of the free loop terms on the
disjoint union of diagram carriers modulo the loop equations, diagram transitions, and local
operation preservation.
-/

namespace OMA.P_mo_488769

open OMA.S_mo_488769 CategoryTheory CategoryTheory.Limits

universe u v

private lemma hom_ext {A B : Loop.{u}} {f g : Hom A B} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private def limitLoop {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Loop.{u} where
  carrier := {s : ∀ j : J, (F.obj j).carrier // ∀ {j k : J} (f : j ⟶ k), (F.map f).toFun (s j) = s k}
  unit := ⟨fun j => (F.obj j).unit, fun f => (F.map f).map_unit⟩
  op o x y := ⟨fun j => (F.obj j).op o (x.1 j) (y.1 j), fun {j k} f => by
    calc (F.map f).toFun ((F.obj j).op o (x.1 j) (y.1 j))
        = (F.obj k).op o ((F.map f).toFun (x.1 j)) ((F.map f).toFun (y.1 j)) :=
          (F.map f).map_op o (x.1 j) (y.1 j)
      _ = (F.obj k).op o (x.1 k) (y.1 k) := by rw [x.2 f, y.2 f]⟩
  one_mul x := Subtype.ext (funext fun j => (F.obj j).one_mul (x.1 j))
  mul_one x := Subtype.ext (funext fun j => (F.obj j).mul_one (x.1 j))
  mul_ldiv x y := Subtype.ext (funext fun j => (F.obj j).mul_ldiv (x.1 j) (y.1 j))
  ldiv_mul x y := Subtype.ext (funext fun j => (F.obj j).ldiv_mul (x.1 j) (y.1 j))
  rdiv_mul x y := Subtype.ext (funext fun j => (F.obj j).rdiv_mul (x.1 j) (y.1 j))
  mul_rdiv x y := Subtype.ext (funext fun j => (F.obj j).mul_rdiv (x.1 j) (y.1 j))

private def limitCone {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Cone F where
  pt := limitLoop F
  π :=
    { app := fun j =>
        { toFun := fun s => s.1 j
          map_unit := rfl
          map_op := fun _ _ _ => rfl }
      naturality := fun {j k} f => by
        apply hom_ext
        funext s
        exact (s.2 f).symm }

private def isLimitCone {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :
    IsLimit (limitCone F) where
  lift c :=
    { toFun := fun a => ⟨fun j => (c.π.app j).toFun a, fun {j k} f => by
        have hw := congrArg Hom.toFun (c.w f)
        exact congrFun hw a⟩
      map_unit := Subtype.ext (funext fun j => (c.π.app j).map_unit)
      map_op := fun o x y => Subtype.ext (funext fun j => (c.π.app j).map_op o x y) }
  fac _ _ := rfl
  uniq c m hm := by
    apply hom_ext
    funext a
    apply Subtype.ext
    funext j
    have hj := congrArg Hom.toFun (hm j)
    exact congrFun hj a

private inductive Term (J : Type u) [Category.{v} J] (F : J ⥤ Loop.{u}) : Type u where
  | var : (j : J) → (F.obj j).carrier → Term J F
  | unit : Term J F
  | op : Op → Term J F → Term J F → Term J F

private inductive Rel {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :
    Term J F → Term J F → Prop where
  | refl : ∀ x, Rel F x x
  | symm : ∀ {x y}, Rel F x y → Rel F y x
  | trans : ∀ {x y z}, Rel F x y → Rel F y z → Rel F x z
  | op_congr : ∀ o {x₁ x₂ y₁ y₂}, Rel F x₁ x₂ → Rel F y₁ y₂ →
      Rel F (.op o x₁ y₁) (.op o x₂ y₂)
  | one_mul : ∀ x, Rel F (.op .mul .unit x) x
  | mul_one : ∀ x, Rel F (.op .mul x .unit) x
  | mul_ldiv : ∀ x y, Rel F (.op .mul x (.op .ldiv x y)) y
  | ldiv_mul : ∀ x y, Rel F (.op .ldiv x (.op .mul x y)) y
  | rdiv_mul : ∀ x y, Rel F (.op .mul (.op .rdiv x y) y) x
  | mul_rdiv : ∀ x y, Rel F (.op .rdiv (.op .mul x y) y) x
  | map : ∀ {j k : J} (f : j ⟶ k) (x : (F.obj j).carrier),
      Rel F (.var k ((F.map f).toFun x)) (.var j x)
  | var_unit : ∀ j, Rel F (.var j (F.obj j).unit) .unit
  | var_op : ∀ j o x y,
      Rel F (.var j ((F.obj j).op o x y)) (.op o (.var j x) (.var j y))

private def colimitOp {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) (o : Op) :
    Quot (Rel F) → Quot (Rel F) → Quot (Rel F) :=
  Quot.lift₂ (fun x y => Quot.mk (Rel F) (.op o x y))
    (fun _ _ _ h => Quot.sound (Rel.op_congr o (Rel.refl _) h))
    (fun _ _ _ h => Quot.sound (Rel.op_congr o h (Rel.refl _)))

private def colimitLoop {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Loop.{u} where
  carrier := Quot (Rel F)
  unit := Quot.mk (Rel F) .unit
  op := colimitOp F
  one_mul := Quot.ind fun x => Quot.sound (Rel.one_mul x)
  mul_one := Quot.ind fun x => Quot.sound (Rel.mul_one x)
  mul_ldiv := Quot.ind fun x => Quot.ind fun y => Quot.sound (Rel.mul_ldiv x y)
  ldiv_mul := Quot.ind fun x => Quot.ind fun y => Quot.sound (Rel.ldiv_mul x y)
  rdiv_mul := Quot.ind fun x => Quot.ind fun y => Quot.sound (Rel.rdiv_mul x y)
  mul_rdiv := Quot.ind fun x => Quot.ind fun y => Quot.sound (Rel.mul_rdiv x y)

private def colimitCocone {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) : Cocone F where
  pt := colimitLoop F
  ι :=
    { app := fun j =>
        { toFun := fun x => Quot.mk (Rel F) (.var j x)
          map_unit := Quot.sound (Rel.var_unit j)
          map_op := fun o x y => Quot.sound (Rel.var_op j o x y) }
      naturality := fun {j k} f => by
        apply hom_ext
        funext x
        exact Quot.sound (Rel.map f x) }

private def evalTerm {J : Type u} [Category.{v} J] {F : J ⥤ Loop.{u}} (s : Cocone F) :
    Term J F → s.pt.carrier
  | .var j x => (s.ι.app j).toFun x
  | .unit => s.pt.unit
  | .op o a b => s.pt.op o (evalTerm s a) (evalTerm s b)

private lemma evalTerm_respects {J : Type u} [Category.{v} J] {F : J ⥤ Loop.{u}} (s : Cocone F) :
    ∀ {a b : Term J F}, Rel F a b → evalTerm s a = evalTerm s b := by
  intro a b h
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | op_congr o _ _ ih1 ih2 => simp [evalTerm, ih1, ih2]
  | one_mul => exact s.pt.one_mul _
  | mul_one => exact s.pt.mul_one _
  | mul_ldiv => exact s.pt.mul_ldiv _ _
  | ldiv_mul => exact s.pt.ldiv_mul _ _
  | rdiv_mul => exact s.pt.rdiv_mul _ _
  | mul_rdiv => exact s.pt.mul_rdiv _ _
  | map f x =>
    have hw := congrArg Hom.toFun (s.w f)
    exact congrFun hw x
  | var_unit j => exact (s.ι.app j).map_unit
  | var_op j o x y => exact (s.ι.app j).map_op o x y

private def isColimitCocone {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u}) :
    IsColimit (colimitCocone F) where
  desc s :=
    { toFun := Quot.lift (evalTerm s) (fun _ _ h => evalTerm_respects s h)
      map_unit := rfl
      map_op := fun o => Quot.ind fun a => Quot.ind fun b => rfl }
  fac _ _ := rfl
  uniq s m hm := by
    apply hom_ext
    funext q
    refine Quot.inductionOn q fun t => ?_
    induction t with
    | var j x =>
      have hj := congrArg Hom.toFun (hm j)
      exact congrFun hj x
    | unit => exact m.map_unit
    | op o a b iha ihb =>
      exact (m.map_op o (Quot.mk (Rel F) a : (colimitLoop F).carrier)
        (Quot.mk (Rel F) b : (colimitLoop F).carrier)).trans
        (congrArg₂ (s.pt.op o) iha ihb)

theorem main_proof : HasLimitsOfSize.{v,u} Loop.{u} ∧ HasColimitsOfSize.{v,u} Loop.{u} := by
  constructor
  · exact ⟨fun J _ => ⟨fun F => ⟨⟨limitCone F, isLimitCone F⟩⟩⟩⟩
  · exact ⟨fun J _ => ⟨fun F => ⟨⟨colimitCocone F, isColimitCocone F⟩⟩⟩⟩

end OMA.P_mo_488769

theorem OMA.solution : type_of% @OMA.S_mo_488769.main := OMA.P_mo_488769.main_proof
