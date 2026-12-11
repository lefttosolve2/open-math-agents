import OMAStatements.S_mo_302886

open OMA.S_mo_302886
open CategoryTheory

namespace OMA.P_mo_302886

universe u v u' v' u'' v'' w

variable {A : Type u} [Category.{v} A]
  {B : Type u'} [Category.{v'} B]
  {E : Type u''} [Category.{v''} E]
  {J : A ⥤ E} {L : A ⥤ B} {R : B ⥤ E}

lemma unit_formula (h : RelAdjHom J L R) (a : A) (b : B) (f : L.obj a ⟶ b) :
    h.homEquiv a b f = h.homEquiv a (L.obj a) (𝟙 (L.obj a)) ≫ R.map f := by
  simpa only [Category.id_comp] using h.homEquiv_naturality_right (𝟙 (L.obj a)) f

def toUnit (h : RelAdjHom J L R) : RelAdjUnit J L R where
  unit :=
    { app := fun a => h.homEquiv a (L.obj a) (𝟙 (L.obj a))
      naturality := by
        intro a b f
        rw [Functor.comp_map, ← unit_formula]
        simpa only [Functor.comp_map, Category.comp_id] using
          (h.homEquiv_naturality_left f (𝟙 (L.obj b))).symm }
  universal := by
    intro a b
    convert (h.homEquiv a b).bijective using 1
    funext f
    exact (unit_formula h a b f).symm

noncomputable def toHom (h : RelAdjUnit J L R) : RelAdjHom J L R where
  homEquiv a b := Equiv.ofBijective _ (h.universal a b)
  homEquiv_naturality_left := by
    intro a' a b f g
    change h.unit.app a' ≫ R.map (L.map f ≫ g) =
      J.map f ≫ (h.unit.app a ≫ R.map g)
    rw [R.map_comp, ← Category.assoc, ← Category.assoc]
    rw [← Functor.comp_map, ← h.unit.naturality]
  homEquiv_naturality_right := by
    intro a b b' g k
    change h.unit.app a ≫ R.map (g ≫ k) = (h.unit.app a ≫ R.map g) ≫ R.map k
    rw [R.map_comp, Category.assoc]

noncomputable def relEquiv : RelAdjHom J L R ≃ RelAdjUnit J L R where
  toFun := toUnit
  invFun := toHom
  left_inv h := by
    have he : (toHom (toUnit h)).homEquiv = h.homEquiv := by
      funext a b
      apply Equiv.ext
      intro f
      exact (unit_formula h a b f).symm
    generalize toHom (toUnit h) = k at he ⊢
    cases h
    cases k
    cases he
    rfl
  right_inv h := by
    have he : (toUnit (toHom h)).unit = h.unit := by
      ext a
      change h.unit.app a ≫ R.map (𝟙 (L.obj a)) = h.unit.app a
      simp
    generalize toUnit (toHom h) = k at he ⊢
    cases h
    cases k
    cases he
    rfl

def trEquiv : (B ⥤ P.{w,u,v} A) ≃ (A ⥤ PSharp.{w,u',v'} B) where
  toFun F := epsOp.{w} A ⋙ PSharpMap.{w} F
  invFun G := eta.{w} B ⋙ PMap.{w} G
  left_inv F := by rfl
  right_inv G := by rfl

def trHom {F G : B ⥤ P.{w,u,v} A} (α : F ⟶ G) :
    trEquiv G ⟶ trEquiv F where
  app a := Quiver.Hom.op
    { app b := (α.app b).app (Opposite.op a)
      naturality := by
        intro b c f
        exact congrFun (congrArg NatTrans.app (α.naturality f)) (Opposite.op a) }
  naturality := by
    intro a c f
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext b
    exact ((α.app b).naturality f.op).symm

def untrHom {F G : B ⥤ P.{w,u,v} A} (α : trEquiv G ⟶ trEquiv F) :
    F ⟶ G where
  app b :=
    { app a := (α.app a.unop).unop.app b
      naturality := by
        intro a c f
        exact (congrFun (congrArg NatTrans.app (congrArg Quiver.Hom.unop
          (α.naturality f.unop))) b).symm }
  naturality := by
    intro b c f
    apply NatTrans.ext
    funext a
    exact (α.app a.unop).unop.naturality f

def trHomEquiv {F G : B ⥤ P.{w,u,v} A} :
    (F ⟶ G) ≃ (trEquiv G ⟶ trEquiv F) where
  toFun := trHom
  invFun := untrHom
  left_inv _ := by rfl
  right_inv _ := by rfl

end OMA.P_mo_302886

open OMA.P_mo_302886

theorem OMA.solution : type_of% @OMA.S_mo_302886.main := by
  constructor
  · intro A iA B iB E iE J L R
    exact ⟨relEquiv, fun h a => rfl⟩
  · intro A iA B iB
    refine ⟨trEquiv, fun {_ _} => trHomEquiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros
    all_goals rfl
