import OMAStatements.S_mo_307040

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
open OMA.S_mo_307040

namespace OMA.P_mo_307040

universe u

variable {B : Type*} [Bicategory B]

def mapPost (T : Pseudofunctor B B) {a b c : B} (g : b ⟶ c) :
    postcomp a g ⋙ T.mapFunctor a c ≅ T.mapFunctor a b ⋙ postcomp (T.obj a) (T.map g) :=
  NatIso.ofComponents (fun f => T.mapComp f g) (by
    intro f h η
    change T.map₂ (η ▷ g) ≫ (T.mapComp h g).hom =
      (T.mapComp f g).hom ≫ T.map₂ η ▷ T.map g
    rw [T.map₂_whisker_right]
    simp)

def mapPre (T : Pseudofunctor B B) {a b c : B} (f : a ⟶ b) :
    precomp c f ⋙ T.mapFunctor a c ≅ T.mapFunctor b c ⋙ precomp (T.obj c) (T.map f) :=
  NatIso.ofComponents (fun g => T.mapComp f g) (by
    intro g h η
    change T.map₂ (f ◁ η) ≫ (T.mapComp f h).hom =
      (T.mapComp f g).hom ≫ T.map f ◁ T.map₂ η
    rw [T.map₂_whisker_left]
    simp)

def strongIso {F G : Pseudofunctor B B} (s : F ⟶ G) (a b : B) :
    F.mapFunctor a b ⋙ postcomp (F.obj a) (s.app b) ≅
      G.mapFunctor a b ⋙ precomp (G.obj b) (s.app a) :=
  NatIso.ofComponents (fun f => s.naturality f) (by
    intro f g η
    exact s.naturality_naturality η)

variable {T : Endofunctor.{u}} (M : FrobeniusPseudomonad T)

abbrev eps := M.multiplication ≫ M.functional

abbrev forward (A X : Groupoids.{u}) :=
  T.mapFunctor A (T.obj X) ⋙ postcomp (T.obj A) ((eps M).app X)

abbrev reverse (A X : Groupoids.{u}) :=
  T.mapFunctor (T.obj A) X ⋙ precomp (T.obj X) (M.coevaluation.app A)

set_option maxHeartbeats 1000000 in
def revFwd (A X : Groupoids.{u}) :
    forward M A X ⋙ reverse M A X ≅ 𝟭 (A ⟶ T.obj X) := by
  let e1 := Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (T.mapFunctor A (T.obj X))
      (mapPost T (a := T.obj A) ((eps M).app X)))
    (precomp (T.obj X) (M.coevaluation.app A))
  let e2 := Functor.isoWhiskerLeft ((T.comp T).mapFunctor A (T.obj X))
    (associatorNatIsoMiddle (M.coevaluation.app A) (T.map ((eps M).app X))).symm
  let e3 := Functor.isoWhiskerRight (strongIso M.coevaluation A (T.obj X)).symm
    (postcomp A (T.map ((eps M).app X)))
  let e4 := associatorNatIsoLeft A (M.coevaluation.app (T.obj X)) (T.map ((eps M).app X))
  let e5 := (postcomposing A (T.obj X) (T.obj X)).mapIso (M.rightTriangle.app X)
  let e6 := rightUnitorNatIso A (T.obj X)
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6

set_option maxHeartbeats 1000000 in
def fwdRev (A X : Groupoids.{u}) :
    reverse M A X ⋙ forward M A X ≅ 𝟭 (T.obj A ⟶ X) := by
  let e1 := Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft (T.mapFunctor (T.obj A) X)
      (mapPre T (c := T.obj X) (M.coevaluation.app A)))
    (postcomp (T.obj A) ((eps M).app X))
  let e2 := Functor.isoWhiskerLeft ((T.comp T).mapFunctor (T.obj A) X)
    (associatorNatIsoMiddle (T.map (M.coevaluation.app A)) ((eps M).app X))
  let e3 := Functor.isoWhiskerRight (strongIso (eps M) (T.obj A) X)
    (precomp X (T.map (M.coevaluation.app A)))
  let e4 := (associatorNatIsoRight (T.map (M.coevaluation.app A)) ((eps M).app (T.obj A)) X).symm
  let e5 := (precomposing (T.obj A) (T.obj A) X).mapIso (M.leftTriangle.app A)
  let e6 := leftUnitorNatIso (T.obj A) X
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4 ≪≫ e5 ≪≫ e6

def homEq (A X : Groupoids.{u}) : (A ⟶ T.obj X) ≌ (T.obj A ⟶ X) :=
  CategoryTheory.Equivalence.mk (forward M A X) (reverse M A X) (revFwd M A X).symm (fwdRev M A X)

abbrev U : Groupoids.{u} := Grpd.of (Discrete PUnit.{u+1})
abbrev pt : Discrete PUnit.{u+1} := ⟨PUnit.unit⟩

abbrev point {X : Groupoids.{u}} (x : X) : U.{u} ⟶ X :=
  InducedBicategory.mkHom (Functor.fromPUnit x).toCatHom

def ptMap {X : Groupoids.{u}} {x y : X} (f : x ⟶ y) : point x ⟶ point y :=
  ⟨⟨(Functor.const (Discrete PUnit.{u+1})).map f⟩⟩

def toNatIso {X Y : Groupoids.{u}} {f g : X ⟶ Y} (i : f ≅ g) :
    f.hom.toFunctor ≅ g.hom.toFunctor where
  hom := i.hom.hom.toNatTrans
  inv := i.inv.hom.toNatTrans
  hom_inv_id := congrArg (fun a : f ⟶ f => a.hom.toNatTrans) i.hom_inv_id
  inv_hom_id := congrArg (fun a : g ⟶ g => a.hom.toNatTrans) i.inv_hom_id

instance termHomSub {X : Groupoids.{u}} (f g : X ⟶ U.{u}) : Subsingleton (f ⟶ g) :=
  ⟨fun a b => by
    ext x
    exact @Subsingleton.elim ((_ : Discrete PUnit.{u+1}) ⟶ _) (inferInstance) _ _⟩

def fromNatIso {X Y : Groupoids.{u}} {f g : X ⟶ Y} (e : f.hom.toFunctor ≅ g.hom.toFunctor) : f ≅ g where
  hom := ⟨⟨e.hom⟩⟩
  inv := ⟨⟨e.inv⟩⟩
  hom_inv_id := congrArg (fun η : f.hom.toFunctor ⟶ f.hom.toFunctor => (⟨⟨η⟩⟩ : f ⟶ f)) e.hom_inv_id
  inv_hom_id := congrArg (fun η : g.hom.toFunctor ⟶ g.hom.toFunctor => (⟨⟨η⟩⟩ : g ⟶ g)) e.inv_hom_id

def termIso {X : Groupoids.{u}} (f g : X ⟶ U.{u}) : f ≅ g :=
  fromNatIso (@Functor.punitExt (Grpd.forgetToCat.obj X) (Cat.str _) f.hom.toFunctor g.hom.toFunctor)

noncomputable def uniqueTU (x y : T.obj U.{u}) : Unique (x ⟶ y) := by
  let E := homEq M U U
  let f := point x
  let g := point y
  let i := E.functor.preimageIso (termIso (E.functor.obj f) (E.functor.obj g))
  refine { default := (toNatIso i).hom.app pt, uniq := ?_ }
  intro h
  have e : ptMap h = i.hom := E.functor.map_injective (Subsingleton.elim _ _)
  exact congrArg (fun a : f ⟶ g => a.hom.toNatTrans.app pt) e

def functionalIso (X : Groupoids.{u}) :
    postcomp U.{u} (M.unit.app X) ⋙ forward M U X ≅ precomp X (M.functional.app U) :=
  calc
    _ ≅ T.mapFunctor U X ⋙ postcomp (T.obj U) (T.map (M.unit.app X)) ⋙ postcomp (T.obj U) ((eps M).app X) :=
      by
        have e := Functor.isoWhiskerRight (mapPost T (a := U) (M.unit.app X))
          (postcomp (T.obj U) ((eps M).app X))
        exact e
    _ ≅ T.mapFunctor U X ⋙ postcomp (T.obj U) (T.map (M.unit.app X) ≫ M.multiplication.app X ≫ M.functional.app X) :=
      Functor.isoWhiskerLeft _ (associatorNatIsoLeft _ _ _)
    _ ≅ T.mapFunctor U X ⋙ postcomp (T.obj U) (M.functional.app X) :=
      Functor.isoWhiskerLeft _ ((postcomposing _ _ _).mapIso ((α_ _ _ _).symm ≪≫
        whiskerRightIso (M.rightUnit.app X) _ ≪≫ λ_ _))
    _ ≅ _ := strongIso M.functional U X

noncomputable def precompEquiv (X : Groupoids.{u}) : (U.{u} ⟶ X) ≌ (T.obj U ⟶ X) := by
  let f := M.functional.app U
  let g := M.unit.app U
  letI (x y : T.obj U.{u}) : Unique (x ⟶ y) := uniqueTU M x y
  let i : g ≫ f ≅ 𝟙 U := termIso _ _
  let j : f ≫ g ≅ 𝟙 (T.obj U) :=
    InducedBicategory.isoMk (Cat.Hom.isoMk (NatIso.ofComponents (fun _ =>
      { hom := default, inv := default, hom_inv_id := Subsingleton.elim _ _,
        inv_hom_id := Subsingleton.elim _ _ }) (fun _ => Subsingleton.elim _ _)))
  exact CategoryTheory.Equivalence.mk (precomp X f) (precomp X g)
    ((associatorNatIsoRight _ _ _).symm ≪≫ (precomposing _ _ X).mapIso i ≪≫ leftUnitorNatIso _ _).symm
    ((associatorNatIsoRight _ _ _).symm ≪≫ (precomposing _ _ X).mapIso j ≪≫ leftUnitorNatIso _ _)

def eval (X : Groupoids.{u}) : (U.{u} ⟶ X) ⥤ X where
  obj f := f.hom.toFunctor.obj pt
  map η := η.hom.toNatTrans.app pt

theorem evalEq (X : Groupoids.{u}) : (eval X).IsEquivalence := by
  let G : X ⥤ (U.{u} ⟶ X) := { obj := point, map := ptMap }
  refine Functor.IsEquivalence.mk' G ?_ ?_
  · refine NatIso.ofComponents (fun f => ?_) ?_
    · apply fromNatIso
      exact @Discrete.natIso (Grpd.forgetToCat.obj X) (Cat.str _) _ _ _
        (fun x => eqToIso (by obtain rfl : x = pt := Subsingleton.elim _ _; rfl))
    · intro f g η
      ext x
      obtain rfl : x = pt := @Subsingleton.elim (Discrete PUnit.{u+1}) inferInstance x pt
      change η.hom.toNatTrans.app pt ≫ 𝟙 _ = 𝟙 _ ≫ η.hom.toNatTrans.app pt
      simp
  · refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro x y f
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    simp

end OMA.P_mo_307040

open OMA.P_mo_307040

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307040.main) := by
  rintro ⟨T, M, X, h⟩
  letI : (forward M U X).IsEquivalence := (homEq M U X).isEquivalence_functor
  letI : (precomp X (M.functional.app U)).IsEquivalence := (precompEquiv M X).isEquivalence_functor
  haveI : (postcomp U (M.unit.app X) ⋙ forward M U X).IsEquivalence := (Functor.isEquivalence_iff_of_iso (functionalIso M X)).mpr ((precompEquiv M X).isEquivalence_functor)
  haveI : (postcomp U (M.unit.app X)).IsEquivalence := Functor.isEquivalence_of_comp_right (postcomp U (M.unit.app X)) (forward M U X)
  letI : (eval X).IsEquivalence := evalEq X
  letI : (eval (T.obj X)).IsEquivalence := evalEq (T.obj X)
  haveI : (eval X ⋙ (M.unit.app X).hom.toFunctor).IsEquivalence := by
    change (postcomp U (M.unit.app X) ⋙ eval (T.obj X)).IsEquivalence
    infer_instance
  exact h (Functor.isEquivalence_of_comp_left (eval X) (M.unit.app X).hom.toFunctor)
