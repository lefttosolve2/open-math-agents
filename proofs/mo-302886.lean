-- Upstream: statements/mo-302886.lean (declaration OMA.S_mo_302886.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_302886
import Mathlib

namespace OMA.S_mo_302886

open CategoryTheory Opposite

universe u₁ v₁ u₂ v₂ u₃ v₃ w₁

section Part1

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {E : Type u₃} [Category.{v₃} E] (J : A ⥤ E) (L : A ⥤ B) (R : B ⥤ E)

def toUnit (h : RelAdjHom J L R) : RelAdjUnit J L R where
  unit :=
    { app := fun a => h.homEquiv a (L.obj a) (𝟙 (L.obj a))
      naturality := fun a a' f => by
        rw [← h.homEquiv_naturality_left, Category.comp_id, Functor.comp_map,
          ← h.homEquiv_naturality_right, Category.id_comp] }
  universal a b := by
    have : (fun f : L.obj a ⟶ b => h.homEquiv a (L.obj a) (𝟙 (L.obj a)) ≫ R.map f) =
        h.homEquiv a b := by
      funext f
      rw [← h.homEquiv_naturality_right, Category.id_comp]
    simp only [this]
    exact (h.homEquiv a b).bijective

noncomputable def ofUnit (u : RelAdjUnit J L R) : RelAdjHom J L R where
  homEquiv a b := Equiv.ofBijective _ (u.universal a b)
  homEquiv_naturality_left f g := by
    simp only [Equiv.ofBijective_apply, Functor.map_comp]
    have := u.unit.naturality f
    simp only [Functor.comp_map] at this
    rw [← Category.assoc, ← this, Category.assoc]
  homEquiv_naturality_right g h := by
    simp only [Equiv.ofBijective_apply, Functor.map_comp, Category.assoc]

noncomputable def relEquiv : RelAdjHom J L R ≃ RelAdjUnit J L R where
  toFun := toUnit J L R
  invFun := ofUnit J L R
  left_inv h := by
    cases h with
    | mk hE hl hr =>
      simp only [toUnit, ofUnit, RelAdjHom.mk.injEq]
      funext a b
      ext g
      simp only [Equiv.ofBijective_apply]
      rw [← hr, Category.id_comp]
  right_inv u := by
    cases u with
    | mk un uv =>
      simp only [toUnit, ofUnit, RelAdjUnit.mk.injEq]
      ext a
      simp

end Part1

section Part2

variable (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B]

def phiFun (F : B ⥤ P.{w₁, u₁, v₁} A) : A ⥤ PSharp.{w₁, u₂, v₂} B where
  obj a := op
    { obj := fun b => (F.obj b).obj (op a)
      map := fun g => (F.map g).app (op a)
      map_id := fun b => by simp
      map_comp := fun g g' => by simp }
  map f := Quiver.Hom.op
    { app := fun b => (F.obj b).map f.op
      naturality := fun b b' g => ((F.map g).naturality f.op).symm }
  map_id a := by
    apply Quiver.Hom.unop_inj
    ext b x
    simp
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext b x
    simp

def phiInv (G : A ⥤ PSharp.{w₁, u₂, v₂} B) : B ⥤ P.{w₁, u₁, v₁} A where
  obj b :=
    { obj := fun a => (G.obj a.unop).unop.obj b
      map := fun f => (G.map f.unop).unop.app b
      map_id := fun a => by simp
      map_comp := fun f f' => by simp }
  map g :=
    { app := fun a => (G.obj a.unop).unop.map g
      naturality := fun a a' f => ((G.map f.unop).unop.naturality g).symm }
  map_id b := by
    ext a x
    simp
  map_comp g g' := by
    ext a x
    simp

def phiEquiv : (B ⥤ P.{w₁, u₁, v₁} A) ≃ (A ⥤ PSharp.{w₁, u₂, v₂} B) where
  toFun := phiFun A B
  invFun := phiInv A B
  left_inv F := rfl
  right_inv G := rfl

def phiHomFun {F G : B ⥤ P.{w₁, u₁, v₁} A} (α : F ⟶ G) : phiFun A B G ⟶ phiFun A B F where
  app a := Quiver.Hom.op
    { app := fun b => (α.app b).app (op a)
      naturality := fun b b' g => by
        have := congrArg (fun t => NatTrans.app t (op a)) (α.naturality g)
        simpa using this }
  naturality a a' f := by
    apply Quiver.Hom.unop_inj
    refine NatTrans.ext (funext fun b => ?_)
    simp only [phiFun, unop_comp, Quiver.Hom.unop_op, NatTrans.comp_app]
    exact ((α.app b).naturality f.op).symm

def phiHomInv {F G : B ⥤ P.{w₁, u₁, v₁} A} (β : phiFun A B G ⟶ phiFun A B F) : F ⟶ G where
  app b :=
    { app := fun a => (β.app a.unop).unop.app b
      naturality := fun a a' f => by
        have := congrArg (fun t => NatTrans.app (Quiver.Hom.unop t) b) (β.naturality f.unop)
        simp only [phiFun, unop_comp, Quiver.Hom.unop_op, NatTrans.comp_app] at this
        exact this.symm }
  naturality b b' g := by
    refine NatTrans.ext (funext fun a => ?_)
    simp only [NatTrans.comp_app]
    exact (β.app a.unop).unop.naturality g

def phiHom {F G : B ⥤ P.{w₁, u₁, v₁} A} : (F ⟶ G) ≃ (phiEquiv A B G ⟶ phiEquiv A B F) where
  toFun := phiHomFun A B
  invFun := phiHomInv A B
  left_inv _ := rfl
  right_inv _ := rfl

end Part2

end OMA.S_mo_302886

open OMA.S_mo_302886 in
theorem OMA.solution : type_of% @OMA.S_mo_302886.main := by
  refine ⟨fun J L R => ⟨relEquiv J L R, fun h a => rfl⟩, fun A _ B _ =>
    ⟨phiEquiv A B, fun {F G} => phiHom A B, fun F a b => rfl, fun F => rfl,
      fun α β => rfl, fun F => rfl, fun G => rfl, rfl, rfl⟩⟩
