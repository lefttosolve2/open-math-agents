import OMAStatements.S_mo_488769
import Mathlib
open CategoryTheory CategoryTheory.Limits
universe u v
namespace OMA.S_mo_488769
theorem Hom.ext {A B : Loop.{u}} {f g : Hom A B} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl
variable {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u})
private abbrev compatible := {x : ∀ j, (F.obj j).carrier //
  ∀ (i j : J) (f : i ⟶ j), (F.map f).toFun (x i) = x j}
private def limObj : Loop.{u} where
  carrier := compatible F
  unit := ⟨fun j => (F.obj j).unit, fun i j f => (F.map f).map_unit⟩
  op o x y := ⟨fun j => (F.obj j).op o (x.val j) (y.val j), fun i j f => by
    rw [(F.map f).map_op, x.property i j f, y.property i j f]⟩
  one_mul x := Subtype.ext (funext fun j => (F.obj j).one_mul (x.val j))
  mul_one x := Subtype.ext (funext fun j => (F.obj j).mul_one (x.val j))
  mul_ldiv x y := Subtype.ext (funext fun j => (F.obj j).mul_ldiv (x.val j) (y.val j))
  ldiv_mul x y := Subtype.ext (funext fun j => (F.obj j).ldiv_mul (x.val j) (y.val j))
  rdiv_mul x y := Subtype.ext (funext fun j => (F.obj j).rdiv_mul (x.val j) (y.val j))
  mul_rdiv x y := Subtype.ext (funext fun j => (F.obj j).mul_rdiv (x.val j) (y.val j))
private def loopCone : Cone F where
  pt := limObj F
  π := {
    app j := ⟨fun x => x.val j, rfl, fun _ _ _ => rfl⟩
    naturality i j f := Hom.ext (funext fun x => (x.property i j f).symm) }
private def loopLimit : IsLimit (loopCone F) where
  lift s := {
    toFun x := ⟨fun j => (s.π.app j).toFun x, fun i j f =>
      (congrArg (fun g : s.pt ⟶ F.obj j => g.toFun x) (s.π.naturality f)).symm⟩
    map_unit := Subtype.ext (funext fun j => (s.π.app j).map_unit)
    map_op o x y := Subtype.ext (funext fun j => (s.π.app j).map_op o x y) }
  fac s j := Hom.ext rfl
  uniq s m h := Hom.ext (funext fun x => Subtype.ext (funext fun j =>
    congrArg (fun g : s.pt ⟶ F.obj j => g.toFun x) (h j)))
private inductive Term (X : Type u)
  | gen : X → Term X
  | unit : Term X
  | bin : Op → Term X → Term X → Term X
private abbrev Gen := Σ j, (F.obj j).carrier
private def eval (F : J ⥤ Loop.{u}) (s : Cocone F) : Term (Gen F) → s.pt.carrier
  | .gen ⟨j, x⟩ => (s.ι.app j).toFun x
  | .unit => s.pt.unit
  | .bin o x y => s.pt.op o (eval F s x) (eval F s y)
private def rel (F : J ⥤ Loop.{u}) : Setoid (Term (Gen F)) where
  r x y := ∀ s : Cocone F, eval F s x = eval F s y
  iseqv := ⟨fun _ _ => rfl, fun h s => (h s).symm, fun h k s => (h s).trans (k s)⟩
private abbrev q (F : J ⥤ Loop.{u}) (x : Term (Gen F)) : Quotient (rel F) := Quotient.mk _ x
private def colObj (F : J ⥤ Loop.{u}) : Loop.{u} where
  carrier := Quotient (rel F)
  unit := q F .unit
  op o := Quotient.map₂ (Term.bin o) (fun _ _ hx _ _ hy => by
    change (∀ s : Cocone F, eval F s _ = eval F s _) at hx hy ⊢
    intro s
    exact congrArg₂ (s.pt.op o) (hx s) (hy s))
  one_mul x := Quotient.inductionOn x fun a => Quotient.sound (show ∀ s : Cocone F, _ from
    fun s => s.pt.one_mul (eval F s a))
  mul_one x := Quotient.inductionOn x fun a => Quotient.sound (show ∀ s : Cocone F, _ from
    fun s => s.pt.mul_one (eval F s a))
  mul_ldiv x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (show ∀ s : Cocone F, _ from
    fun s => s.pt.mul_ldiv (eval F s a) (eval F s b))
  ldiv_mul x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (show ∀ s : Cocone F, _ from
    fun s => s.pt.ldiv_mul (eval F s a) (eval F s b))
  rdiv_mul x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (show ∀ s : Cocone F, _ from
    fun s => s.pt.rdiv_mul (eval F s a) (eval F s b))
  mul_rdiv x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (show ∀ s : Cocone F, _ from
    fun s => s.pt.mul_rdiv (eval F s a) (eval F s b))
private def loopCocone (F : J ⥤ Loop.{u}) : Cocone F where
  pt := colObj F
  ι := {
    app j := {
      toFun x := q F (.gen ⟨j, x⟩)
      map_unit := Quotient.sound (show ∀ s : Cocone F, _ from fun s => (s.ι.app j).map_unit)
      map_op o x y := Quotient.sound (show ∀ s : Cocone F, _ from fun s => (s.ι.app j).map_op o x y) }
    naturality i j f := Hom.ext (funext fun x => by
      apply Quotient.sound
      intro s
      exact congrArg (fun g : F.obj i ⟶ s.pt => g.toFun x) (s.ι.naturality f)) }
private def descend (F : J ⥤ Loop.{u}) (s : Cocone F) : (colObj F) ⟶ s.pt where
  toFun := Quotient.lift (eval F s) (fun _ _ h => h s)
  map_unit := rfl
  map_op _ x y := Quotient.inductionOn₂ x y fun _ _ => rfl
private def loopColimit (F : J ⥤ Loop.{u}) : IsColimit (loopCocone F) where
  desc := descend F
  fac s j := Hom.ext rfl
  uniq s m h := Hom.ext (funext fun x => Quotient.inductionOn x fun t => by
    change m.toFun (q F t) = eval F s t
    induction t with
    | gen a => exact congrArg (fun g : F.obj a.1 ⟶ s.pt => g.toFun a.2) (h a.1)
    | unit => exact m.map_unit
    | bin o a b ha hb =>
      exact (m.map_op o (q F a) (q F b)).trans (congrArg₂ (s.pt.op o) ha hb))
end OMA.S_mo_488769
open OMA.S_mo_488769 in
theorem OMA.solution : type_of% @OMA.S_mo_488769.main := by
  constructor
  · constructor
    intro J inst
    constructor
    intro F
    exact ⟨⟨loopCone F, loopLimit F⟩⟩
  · constructor
    intro J inst
    constructor
    intro F
    exact ⟨⟨loopCocone F, loopColimit F⟩⟩
