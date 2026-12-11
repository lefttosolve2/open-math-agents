import OMAStatements.S_mo_302886

open CategoryTheory
open OMA.S_mo_302886

namespace OMA.P_mo_302886

section RelativeAdjunction

variable {A : Type*} [Category A]
variable {B : Type*} [Category B]
variable {E : Type*} [Category E]

private def relAdjToUnit {J : A ⥤ E} {L : A ⥤ B} {R : B ⥤ E}
    (h : RelAdjHom J L R) : RelAdjUnit J L R where
  unit :=
    { app := fun a => h.homEquiv a (L.obj a) (𝟙 (L.obj a))
      naturality := fun {a' a} f => by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [← h.homEquiv_naturality_left, Category.comp_id,
          ← h.homEquiv_naturality_right, Category.id_comp] }
  universal := fun a b => by
    have hfun : (fun f : L.obj a ⟶ b =>
        h.homEquiv a (L.obj a) (𝟙 (L.obj a)) ≫ R.map f) = h.homEquiv a b := by
      funext f
      rw [← h.homEquiv_naturality_right, Category.id_comp]
    rw [hfun]
    exact (h.homEquiv a b).bijective

private noncomputable def relAdjOfUnit {J : A ⥤ E} {L : A ⥤ B} {R : B ⥤ E}
    (u : RelAdjUnit J L R) : RelAdjHom J L R where
  homEquiv := fun a b =>
    Equiv.ofBijective (fun f : L.obj a ⟶ b => u.unit.app a ≫ R.map f) (u.universal a b)
  homEquiv_naturality_left := fun {a' a b} f g => by
    change u.unit.app a' ≫ R.map (L.map f ≫ g) = J.map f ≫ (u.unit.app a ≫ R.map g)
    rw [R.map_comp, ← Category.assoc]
    have hnat := u.unit.naturality f
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
    rw [← hnat, Category.assoc]
  homEquiv_naturality_right := fun {a b b'} g h' => by
    change u.unit.app a ≫ R.map (g ≫ h') = (u.unit.app a ≫ R.map g) ≫ R.map h'
    rw [R.map_comp, Category.assoc]

private noncomputable def relAdjEquiv (J : A ⥤ E) (L : A ⥤ B) (R : B ⥤ E) :
    RelAdjHom J L R ≃ RelAdjUnit J L R where
  toFun := relAdjToUnit
  invFun := relAdjOfUnit
  left_inv := fun h => by
    cases h with
    | mk homEquiv hnatL hnatR =>
      dsimp only [relAdjOfUnit, relAdjToUnit]
      congr 1
      funext a b
      ext f
      change homEquiv a (L.obj a) (𝟙 (L.obj a)) ≫ R.map f = homEquiv a b f
      rw [← hnatR, Category.id_comp]
  right_inv := fun u => by
    cases u with
    | mk unit univ =>
      dsimp only [relAdjOfUnit, relAdjToUnit]
      congr 1
      apply NatTrans.ext
      funext a
      change unit.app a ≫ R.map (𝟙 (L.obj a)) = unit.app a
      rw [R.map_id]
      exact Category.comp_id (unit.app a)

end RelativeAdjunction

section StratifiedPresheafAdjunction

private def transpose.{w, u, v, u', v'}
    {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    (F : B ⥤ P.{w, u, v} A) : A ⥤ PSharp.{w, u', v'} B where
  obj a := Opposite.op
    { obj := fun b => (F.obj b).obj (Opposite.op a)
      map := fun g => (F.map g).app (Opposite.op a)
      map_id := fun b => by
        rw [F.map_id]
        rfl
      map_comp := fun g h => by
        rw [F.map_comp]
        rfl }
  map {a₁ a₂} f := Quiver.Hom.op
    { app := fun b => (F.obj b).map f.op
      naturality := fun {b₁ b₂} g => ((F.map g).naturality f.op).symm }
  map_id a := by
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext b
    exact (F.obj b).map_id (Opposite.op a)
  map_comp {a₁ a₂ a₃} f g := by
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext b
    exact (F.obj b).map_comp g.op f.op

private def untranspose.{w, u, v, u', v'}
    {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    (G : A ⥤ PSharp.{w, u', v'} B) : B ⥤ P.{w, u, v} A where
  obj b :=
    { obj := fun a => (G.obj a.unop).unop.obj b
      map := fun f => (G.map f.unop).unop.app b
      map_id := fun a => by
        have h : (G.map (𝟙 a.unop)).unop = 𝟙 (G.obj a.unop).unop := by
          rw [G.map_id]
          rfl
        change (G.map (𝟙 a.unop)).unop.app b = _
        rw [h]
        rfl
      map_comp := fun {a₁ a₂ a₃} f g => by
        have h : (G.map (f ≫ g).unop).unop = (G.map f.unop).unop ≫ (G.map g.unop).unop := by
          change (G.map (g.unop ≫ f.unop)).unop = _
          rw [G.map_comp]
          rfl
        rw [h]
        rfl }
  map {b₁ b₂} g :=
    { app := fun a => (G.obj a.unop).unop.map g
      naturality := fun {a₁ a₂} f => ((G.map f.unop).unop.naturality g).symm }
  map_id b := by
    apply NatTrans.ext
    funext a
    exact (G.obj a.unop).unop.map_id b
  map_comp {b₁ b₂ b₃} g h := by
    apply NatTrans.ext
    funext a
    exact (G.obj a.unop).unop.map_comp g h

private def transposeEquiv.{w, u, v, u', v'}
    (A : Type u) [Category.{v} A] (B : Type u') [Category.{v'} B] :
    (B ⥤ P.{w, u, v} A) ≃ (A ⥤ PSharp.{w, u', v'} B) where
  toFun := transpose.{w, u, v, u', v'}
  invFun := untranspose.{w, u, v, u', v'}
  left_inv _ := rfl
  right_inv _ := rfl

private def transposeHomEquiv.{w, u, v, u', v'}
    {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {F G : B ⥤ P.{w, u, v} A} :
    (F ⟶ G) ≃ (transpose.{w, u, v, u', v'} G ⟶ transpose.{w, u, v, u', v'} F) where
  toFun α :=
    { app := fun a => Quiver.Hom.op
        { app := fun b => (α.app b).app (Opposite.op a)
          naturality := fun {b₁ b₂} g =>
            congrFun (congrArg NatTrans.app (α.naturality g)) (Opposite.op a) }
      naturality := fun {a₁ a₂} f => by
        apply Quiver.Hom.unop_inj
        apply NatTrans.ext
        funext b
        exact ((α.app b).naturality f.op).symm }
  invFun β :=
    { app := fun b =>
        { app := fun a => (β.app a.unop).unop.app b
          naturality := fun {a₁ a₂} f => by
            have h := congrArg Quiver.Hom.unop (β.naturality f.unop)
            exact (congrFun (congrArg NatTrans.app h) b).symm }
      naturality := fun {b₁ b₂} g => by
        apply NatTrans.ext
        funext a
        exact (β.app a.unop).unop.naturality g }
  left_inv _ := rfl
  right_inv _ := rfl

end StratifiedPresheafAdjunction

end OMA.P_mo_302886

theorem OMA.solution : type_of% @OMA.S_mo_302886.main := by
  refine ⟨?_, ?_⟩
  · intro A _ B _ E _ J L R
    exact ⟨OMA.P_mo_302886.relAdjEquiv J L R, fun _ _ => rfl⟩
  · intro A _ B _
    refine ⟨OMA.P_mo_302886.transposeEquiv A B,
      fun {F G} => OMA.P_mo_302886.transposeHomEquiv,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro F a b; rfl
    · intro F; rfl
    · intro F G H α β; rfl
    · intro F; rfl
    · intro G; rfl
    · rfl
    · rfl
