import OMAStatements.S_mo_470320
import Mathlib

-- Problem: mo-470320
-- Upstream: https://mathoverflow.net/questions/470320
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_470320
open OMA.S_mo_470320

universe u v

theorem l1 {C : Cat.{u}} {X Y Z : C.Obj} (i : CatIso C X Y) (f : C.Hom Y Z) :
    C.comp (C.comp f i.hom) i.inv = f := by
  rw [C.assoc, i.hom_inv, C.comp_id]

theorem l2 {C : Cat.{u}} {X Y Z : C.Obj} (i : CatIso C X Y) (f : C.Hom X Z) :
    C.comp (C.comp f i.inv) i.hom = f := by
  rw [C.assoc, i.inv_hom, C.comp_id]

theorem l3 {C : Cat.{u}} {X Y Z : C.Obj} (i : CatIso C X Y) (f : C.Hom Z X) :
    C.comp i.inv (C.comp i.hom f) = f := by
  rw [← C.assoc, i.inv_hom, C.id_comp]

theorem l4 {C : Cat.{u}} {X Y Z : C.Obj} (i : CatIso C X Y) (f : C.Hom Z Y) :
    C.comp i.hom (C.comp i.inv f) = f := by
  rw [← C.assoc, i.hom_inv, C.id_comp]

theorem l5 {C : Cat.{u}} {X Y X' Y' : C.Obj} (i : CatIso C X Y) (j : CatIso C X' Y')
    (m : C.Hom Y' Y) :
    C.comp (C.comp i.hom (C.comp (C.comp i.inv m) j.hom)) j.inv = m := by
  rw [← C.assoc i.hom, l4, l1]

theorem l6 {C : Cat.{u}} {W X Y Z V : C.Obj} (k : C.Hom Z V) (a : C.Hom Y Z) (b : C.Hom X Y)
    (c : C.Hom W X) :
    C.comp (C.comp (C.comp k a) b) c = C.comp k (C.comp (C.comp a b) c) := by
  rw [C.assoc k a b, C.assoc]

theorem inv_nat_left {C : Cat.{u}} {D : Cat.{v}} {L : OMA.S_mo_470320.Functor C D}
    {R : OMA.S_mo_470320.Functor D C} (adj : Adjunction L R)
    {X1 X2 : C.Obj} {Y : D.Obj} (h : C.Hom X1 X2) (g : C.Hom X2 (R.obj Y)) :
    adj.homEquivInv X1 Y (C.comp g h) = D.comp (adj.homEquivInv X2 Y g) (L.map h) := by
  have := adj.naturality_left h (adj.homEquivInv X2 Y g)
  rw [adj.right_inv] at this
  rw [← this, adj.left_inv]

theorem inv_nat_right {C : Cat.{u}} {D : Cat.{v}} {L : OMA.S_mo_470320.Functor C D}
    {R : OMA.S_mo_470320.Functor D C} (adj : Adjunction L R)
    {X : C.Obj} {Y1 Y2 : D.Obj} (k : D.Hom Y1 Y2) (g : C.Hom X (R.obj Y1)) :
    adj.homEquivInv X Y2 (C.comp (R.map k) g) = D.comp k (adj.homEquivInv X Y1 g) := by
  have := adj.naturality_right k (adj.homEquivInv X Y1 g)
  rw [adj.right_inv] at this
  rw [← this, adj.left_inv]

theorem natiso_inv_nat {C : Cat.{u}} {D : Cat.{v}} {F G : OMA.S_mo_470320.Functor C D}
    (η : NatIso F G) {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (F.map f) (η.app X).inv = D.comp (η.app Y).inv (G.map f) := by
  have h := η.naturality f
  calc D.comp (F.map f) (η.app X).inv
      = D.comp (η.app Y).inv (D.comp (η.app Y).hom (D.comp (F.map f) (η.app X).inv)) :=
        (l3 (η.app Y) _).symm
    _ = D.comp (η.app Y).inv (D.comp (D.comp (η.app Y).hom (F.map f)) (η.app X).inv) := by
        rw [D.assoc]
    _ = D.comp (η.app Y).inv (D.comp (D.comp (G.map f) (η.app X).hom) (η.app X).inv) := by
        rw [h]
    _ = D.comp (η.app Y).inv (G.map f) := by rw [l1]

theorem yoneda (C : Cat.{u}) (X Y : C.Obj) (α : ∀ B, C.Hom B X → C.Hom B Y)
    (β : ∀ B, C.Hom B Y → C.Hom B X)
    (hβα : ∀ B f, β B (α B f) = f) (hαβ : ∀ B g, α B (β B g) = g)
    (nat : ∀ (B B' : C.Obj) (h : C.Hom B' B) (f : C.Hom B X),
      α B' (C.comp f h) = C.comp (α B f) h) : Nonempty (CatIso C X Y) := by
  refine ⟨{ hom := α X (C.id X), inv := β Y (C.id Y), hom_inv := ?_, inv_hom := ?_ }⟩
  · rw [← nat, C.id_comp, hαβ]
  · have := nat _ _ (α X (C.id X)) (β Y (C.id Y))
    rw [hαβ, C.id_comp] at this
    calc C.comp (β Y (C.id Y)) (α X (C.id X))
        = β X (α X (C.comp (β Y (C.id Y)) (α X (C.id X)))) := (hβα _ _).symm
      _ = β X (α X (C.id X)) := by rw [this]
      _ = C.id X := hβα _ _

theorem coyoneda (C : Cat.{u}) (X Y : C.Obj) (α : ∀ B, C.Hom X B → C.Hom Y B)
    (β : ∀ B, C.Hom Y B → C.Hom X B)
    (hβα : ∀ B f, β B (α B f) = f) (hαβ : ∀ B g, α B (β B g) = g)
    (nat : ∀ (B B' : C.Obj) (k : C.Hom B B') (f : C.Hom X B),
      α B' (C.comp k f) = C.comp k (α B f)) : Nonempty (CatIso C X Y) := by
  refine ⟨{ hom := β Y (C.id Y), inv := α X (C.id X), hom_inv := ?_, inv_hom := ?_ }⟩
  · rw [← nat, C.comp_id, hαβ]
  · have := nat _ _ (α X (C.id X)) (β Y (C.id Y))
    rw [hαβ, C.comp_id] at this
    calc C.comp (α X (C.id X)) (β Y (C.id Y))
        = β X (α X (C.comp (α X (C.id X)) (β Y (C.id Y)))) := (hβα _ _).symm
      _ = β X (α X (C.id X)) := by rw [this]
      _ = C.id X := hβα _ _

theorem p1A (S : AdjunctionWithDiscrete) (A : S.CRing.Obj) :
    Nonempty (CatIso S.AnAlg (S.G.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)) := by
  refine yoneda S.AnAlg (S.G.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)
    (fun B f => S.adjPi0An.homEquiv B A (S.CRing.comp
      (S.adjPi0Cn.homEquivInv (S.theta.obj B) A (S.adjG.homEquivInv B (S.iotaCn.obj A) f))
      (S.pi0_theta.app B).inv))
    (fun B g => S.adjG.homEquiv B (S.iotaCn.obj A) (S.adjPi0Cn.homEquiv (S.theta.obj B) A
      (S.CRing.comp (S.adjPi0An.homEquivInv B A g) (S.pi0_theta.app B).hom))) ?_ ?_ ?_
  · intro B f
    rw [S.adjPi0An.left_inv]
    erw [l2 (S.pi0_theta.app B)]
    rw [S.adjPi0Cn.right_inv, S.adjG.right_inv]
  · intro B g
    rw [S.adjG.left_inv, S.adjPi0Cn.left_inv]
    erw [l1 (S.pi0_theta.app B)]
    rw [S.adjPi0An.right_inv]
  · intro B B' h f
    have e : S.CRing.comp (S.pi0Cn.map (S.theta.map h)) (S.pi0_theta.app B').inv =
        S.CRing.comp (S.pi0_theta.app B).inv (S.pi0An.map h) := natiso_inv_nat S.pi0_theta h
    rw [inv_nat_left S.adjG, inv_nat_left S.adjPi0Cn]
    erw [S.CRing.assoc, e, ← S.CRing.assoc, S.adjPi0An.naturality_left]

theorem p1B (S : AdjunctionWithDiscrete) (A : S.CRing.Obj) :
    Nonempty (CatIso S.CRing (S.pi0An.obj (S.L.obj (S.iotaCn.obj A))) A) := by
  refine coyoneda S.CRing (S.pi0An.obj (S.L.obj (S.iotaCn.obj A))) A
    (fun B f => S.CRing.comp (S.adjPi0Cn.homEquivInv (S.iotaCn.obj A) B
      (S.CnAlg.comp (S.theta_iota.app B).hom (S.adjL.homEquiv (S.iotaCn.obj A) (S.iotaAn.obj B)
        (S.adjPi0An.homEquiv (S.L.obj (S.iotaCn.obj A)) B f)))) (S.pi0_iotaCn.app A).inv)
    (fun B g => S.adjPi0An.homEquivInv (S.L.obj (S.iotaCn.obj A)) B
      (S.adjL.homEquivInv (S.iotaCn.obj A) (S.iotaAn.obj B)
        (S.CnAlg.comp (S.theta_iota.app B).inv (S.adjPi0Cn.homEquiv (S.iotaCn.obj A) B
          (S.CRing.comp g (S.pi0_iotaCn.app A).hom))))) ?_ ?_ ?_
  · intro B f
    erw [l2 (S.pi0_iotaCn.app A)]
    rw [S.adjPi0Cn.right_inv]
    erw [l3 (S.theta_iota.app B)]
    rw [S.adjL.left_inv, S.adjPi0An.left_inv]
  · intro B g
    rw [S.adjPi0An.right_inv, S.adjL.right_inv]
    erw [l4 (S.theta_iota.app B)]
    rw [S.adjPi0Cn.left_inv]
    erw [l1 (S.pi0_iotaCn.app A)]
  · intro B B' k f
    have e : S.CnAlg.comp (S.theta_iota.app B').hom (S.theta.map (S.iotaAn.map k)) =
        S.CnAlg.comp (S.iotaCn.map k) (S.theta_iota.app B).hom := S.theta_iota.naturality k
    rw [S.adjPi0An.naturality_right, S.adjL.naturality_right]
    erw [← S.CnAlg.assoc, e, S.CnAlg.assoc, inv_nat_right S.adjPi0Cn, S.CRing.assoc]
    rfl

theorem unit_nat {C : Cat.{u}} {D : Cat.{v}} {F : OMA.S_mo_470320.Functor C D}
    (E : IsEquivalence F) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (E.unitIso.app Y).hom f = C.comp (E.inv.map (F.map f)) (E.unitIso.app X).hom :=
  E.unitIso.naturality f

theorem lemA {C : Cat.{u}} {D : Cat.{v}} {F : OMA.S_mo_470320.Functor C D}
    (E : IsEquivalence F) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.comp (E.unitIso.app Y).inv (E.inv.map (F.map f))) (E.unitIso.app X).hom = f := by
  erw [C.assoc, ← unit_nat]
  exact l3 (E.unitIso.app Y) f

theorem inv_faithful {C : Cat.{u}} {D : Cat.{v}} {F : OMA.S_mo_470320.Functor C D}
    (E : IsEquivalence F) {Y1 Y2 : D.Obj} (p q : D.Hom Y1 Y2)
    (h : E.inv.map p = E.inv.map q) : p = q := by
  have cn : ∀ r : D.Hom Y1 Y2, r = D.comp (D.comp (E.counitIso.app Y2).hom
      (F.map (E.inv.map r))) (E.counitIso.app Y1).inv := by
    intro r
    have e : D.comp (E.counitIso.app Y2).hom (F.map (E.inv.map r)) =
        D.comp r (E.counitIso.app Y1).hom := E.counitIso.naturality r
    rw [e]
    exact (l1 (E.counitIso.app Y1) r).symm
  rw [cn p, cn q, h]

theorem full {C : Cat.{u}} {D : Cat.{v}} {F : OMA.S_mo_470320.Functor C D}
    (E : IsEquivalence F) {X B : C.Obj} (m : D.Hom (F.obj X) (F.obj B)) :
    F.map (C.comp (C.comp (E.unitIso.app B).inv (E.inv.map m)) (E.unitIso.app X).hom) = m := by
  apply inv_faithful E
  have e := unit_nat E (C.comp (C.comp (E.unitIso.app B).inv (E.inv.map m)) (E.unitIso.app X).hom)
  have e2 := congrArg (fun t => C.comp t (E.unitIso.app X).inv) e
  beta_reduce at e2
  erw [l1 (E.unitIso.app X)] at e2
  rw [← e2]
  exact l5 (E.unitIso.app B) (E.unitIso.app X) (E.inv.map m)

theorem p3 (S : AdjunctionWithDiscrete) (E : IsEquivalence S.theta) (A : S.CRing.Obj) :
    Nonempty (CatIso S.AnAlg (S.L.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)) := by
  refine coyoneda S.AnAlg (S.L.obj (S.iotaCn.obj A)) (S.iotaAn.obj A)
    (fun B f => S.AnAlg.comp (S.AnAlg.comp (E.unitIso.app B).inv (E.inv.map
      (S.CnAlg.comp (S.adjL.homEquiv (S.iotaCn.obj A) B f) (S.theta_iota.app A).hom)))
      (E.unitIso.app (S.iotaAn.obj A)).hom)
    (fun B g => S.adjL.homEquivInv (S.iotaCn.obj A) B
      (S.CnAlg.comp (S.theta.map g) (S.theta_iota.app A).inv)) ?_ ?_ ?_
  · intro B f
    erw [full E, l1 (S.theta_iota.app A)]
    rw [S.adjL.left_inv]
  · intro B g
    rw [S.adjL.right_inv]
    erw [l2 (S.theta_iota.app A)]
    exact lemA E g
  · intro B B' k f
    have e2 : S.AnAlg.comp k (E.unitIso.app B).inv =
        S.AnAlg.comp (E.unitIso.app B').inv (E.inv.map (S.theta.map k)) :=
      natiso_inv_nat E.unitIso k
    rw [S.adjL.naturality_right]
    erw [S.CnAlg.assoc, E.inv.map_comp, ← S.AnAlg.assoc (E.unitIso.app B').inv, ← e2]
    exact l6 _ _ _ _

def ptCat : Cat.{1} where
  Obj := PUnit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def arrCat : Cat.{1} where
  Obj := ULift Bool
  Hom := fun x y => PLift (x.down = true → y.down = true)
  id := fun _ => ⟨fun h => h⟩
  comp := fun g f => ⟨fun h => g.down (f.down h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def thetaF : OMA.S_mo_470320.Functor arrCat ptCat where
  obj := fun _ => PUnit.unit
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def LF : OMA.S_mo_470320.Functor ptCat arrCat where
  obj := fun _ => ⟨false⟩
  map := fun _ => ⟨fun h => h⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def GF : OMA.S_mo_470320.Functor ptCat arrCat where
  obj := fun _ => ⟨true⟩
  map := fun _ => ⟨fun h => h⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def adjLw : Adjunction LF thetaF where
  homEquiv := fun _ _ _ => ()
  homEquivInv := fun _ _ _ => ⟨fun h => Bool.noConfusion h⟩
  left_inv := fun _ _ _ => rfl
  right_inv := fun _ _ _ => rfl
  naturality_left := fun _ _ => rfl
  naturality_right := fun _ _ => rfl

def adjGw : Adjunction thetaF GF where
  homEquiv := fun _ _ _ => ⟨fun _ => rfl⟩
  homEquivInv := fun _ _ _ => ()
  left_inv := fun _ _ _ => rfl
  right_inv := fun _ _ _ => rfl
  naturality_left := fun _ _ => rfl
  naturality_right := fun _ _ => rfl

def adjId : Adjunction (idFunctor ptCat) (idFunctor ptCat) where
  homEquiv := fun _ _ _ => ()
  homEquivInv := fun _ _ _ => ()
  left_inv := fun _ _ _ => rfl
  right_inv := fun _ _ _ => rfl
  naturality_left := fun _ _ => rfl
  naturality_right := fun _ _ => rfl

def ptIso (X Y : ptCat.Obj) : CatIso ptCat X Y where
  hom := ()
  inv := ()
  hom_inv := rfl
  inv_hom := rfl

def ptNat {C : Cat.{1}} (F G : OMA.S_mo_470320.Functor C ptCat) : NatIso F G where
  app := fun _ => ptIso _ _
  naturality := fun _ => rfl

def wS : AdjunctionWithDiscrete where
  CRing := ptCat
  AnAlg := arrCat
  CnAlg := ptCat
  theta := thetaF
  L := LF
  G := GF
  adjL := adjLw
  adjG := adjGw
  iotaAn := GF
  pi0An := thetaF
  adjPi0An := adjGw
  iotaCn := idFunctor ptCat
  pi0Cn := idFunctor ptCat
  adjPi0Cn := adjId
  theta_iota := ptNat _ _
  pi0_theta := ptNat _ _
  pi0_iotaCn := ptNat _ _

end OMA.Aux_mo_470320

open OMA.S_mo_470320 OMA.Aux_mo_470320 in
theorem OMA.solution : type_of% @OMA.S_mo_470320.main := by
  refine ⟨⟨p1A, p1B, ?_⟩, ?_, ?_⟩
  · intro S A ⟨iso⟩ B
    refine ⟨{ toFun := fun f => S.adjL.homEquiv _ _ (S.AnAlg.comp f iso.hom),
              invFun := fun g => S.AnAlg.comp (S.adjL.homEquivInv _ _ g) iso.inv,
              left_inv := ?_, right_inv := ?_ }⟩
    · intro f
      rw [S.adjL.left_inv, l1]
    · intro g
      rw [l2, S.adjL.right_inv]
  · refine ⟨wS, PUnit.unit, p1A _ _, p1B _ _, ?_⟩
    rintro ⟨iso⟩
    have h := iso.inv.down rfl
    exact Bool.noConfusion h
  · intro S ⟨E⟩ A
    exact ⟨p3 S E A, p1A S A⟩
