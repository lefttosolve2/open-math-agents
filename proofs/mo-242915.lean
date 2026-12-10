import OMAStatements.S_mo_242915

open OMA.S_mo_242915

namespace OMA.P_mo_242915

def equivOfLift {C D : SmallCat} (P : CatFunctor C D)
    (back : ∀ {x y : C.Obj}, D.Hom (P.obj x) (P.obj y) → C.Hom x y)
    (hb : ∀ {x y} (f : D.Hom (P.obj x) (P.obj y)), P.map (back f) = f)
    (inj : ∀ {x y} {f g : C.Hom x y}, P.map f = P.map g → f = g)
    (L : D.Obj → C.Obj) (e : ∀ a, CatIso D a (P.obj (L a))) : IsCatEquiv P := by
  let Q : CatFunctor D C :=
    { obj := L
      map := fun {a b} f => back (D.comp (e a).inv (D.comp f (e b).hom))
      map_id := by
        intro a
        apply inj
        rw [hb, P.map_id, D.id_comp, (e a).inv_hom]
      map_comp := by
        intro a b c f g
        apply inj
        rw [P.map_comp, hb, hb, hb]
        simp only [D.comp_assoc]
        rw [← D.comp_assoc (e b).hom (e b).inv, (e b).hom_inv, D.id_comp] }
  refine ⟨Q, ⟨fun x => ⟨back (e (P.obj x)).hom, back (e (P.obj x)).inv, ?_, ?_⟩, ?_⟩,
    ⟨fun a => catIsoSymm (e a), ?_⟩⟩
  · apply inj
    change P.map (C.comp (back (e (P.obj x)).hom) (back (e (P.obj x)).inv)) = P.map (C.id x)
    rw [P.map_comp, hb, hb, (e (P.obj x)).hom_inv, P.map_id]
  · apply inj
    change P.map (C.comp (back (e (P.obj x)).inv) (back (e (P.obj x)).hom)) = P.map (C.id (L (P.obj x)))
    rw [P.map_comp, hb, hb, (e (P.obj x)).inv_hom, P.map_id]
  · intro x y f
    apply inj
    change P.map (C.comp f (back (e (P.obj y)).hom)) =
      P.map (C.comp (back (e (P.obj x)).hom) (Q.map (P.map f)))
    simp only [P.map_comp, hb, Q]
    rw [← D.comp_assoc (e (P.obj x)).hom, (e (P.obj x)).hom_inv, D.id_comp]
  · intro a b f
    change D.comp (P.map (Q.map f)) (e b).inv = D.comp (e a).inv f
    simp only [Q, hb, D.comp_assoc, (e b).hom_inv, D.comp_id]

def liftInHE {X Y : SmallCat} {F G : CatFunctor X Y} (L : ClovenEqIsoLifting F G)
    (a : HomotopyEqObj F G) : CatIso (homotopyEqCat F G) a ((eqToHomotopyEq F G).obj (L.liftObj a)) := by
  let u := L.liftIso a
  have h := L.liftComm a
  have hi : Y.comp (F.map u.inv) a.iso.hom =
      Y.comp (eqToIso (L.liftObj a).eq).hom (G.map u.inv) := by
    calc
      _ = Y.comp (F.map u.inv) (Y.comp a.iso.hom (Y.comp (G.map u.hom) (G.map u.inv))) := by
        rw [← G.map_comp, u.hom_inv, G.map_id, Y.comp_id]
      _ = Y.comp (F.map u.inv) (Y.comp (Y.comp (F.map u.hom) (eqToIso (L.liftObj a).eq).hom) (G.map u.inv)) := by
        rw [← Y.comp_assoc a.iso.hom, ← h]
      _ = _ := by
        rw [← Y.comp_assoc, ← Y.comp_assoc (F.map u.inv), ← F.map_comp, u.inv_hom, F.map_id, Y.id_comp]
  refine ⟨⟨u.hom,h⟩, ⟨u.inv,hi⟩, ?_, ?_⟩
  · change HomotopyEqHom.mk (X.comp u.hom u.inv) _ = HomotopyEqHom.mk (X.id a.val) _
    congr 1
    exact u.hom_inv
  · change @HomotopyEqHom.mk X Y F G ((eqToHomotopyEq F G).obj (L.liftObj a)) ((eqToHomotopyEq F G).obj (L.liftObj a)) (X.comp u.inv u.hom) _ =
      @HomotopyEqHom.mk X Y F G ((eqToHomotopyEq F G).obj (L.liftObj a)) ((eqToHomotopyEq F G).obj (L.liftObj a)) (X.id (L.liftObj a).val) _
    congr 1
    exact u.inv_hom

theorem exactCrit : ExactCriterion := by
  intro X Y F G
  constructor
  · rintro ⟨E⟩
    let aiso := fun a => catIsoSymm (E.counit.app a)
    refine ⟨⟨E.inv.obj, fun a => ⟨(aiso a).hom.hom, (aiso a).inv.hom, ?_, ?_⟩, fun a => (aiso a).hom.comm⟩⟩
    · exact congrArg HomotopyEqHom.hom (aiso a).hom_inv
    · exact congrArg HomotopyEqHom.hom (aiso a).inv_hom
  · rintro ⟨L⟩
    refine ⟨equivOfLift (eqToHomotopyEq F G) (fun f => ⟨f.hom,f.comm⟩) ?_ ?_ L.liftObj (liftInHE L)⟩
    · intro x y f
      cases f
      rfl
    · intro x y f g h
      cases f
      cases g
      cases h
      rfl

lemma transport_pair {Y : SmallCat} {a b c d : Y.Obj}
    (h : (c,d) = (b,b)) (f : Y.Hom a c) (g : Y.Hom b d)
    (α : CatIso Y a b)
    (hh : (prodCat Y Y).comp (x := (a,b)) (y := (c,d)) (f,g) (eqToIso h).hom = (α.hom,Y.id b))
    : Y.comp f (eqToIso ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)).hom =
      Y.comp α.hom g := by
  have h1 : c = b := congrArg Prod.fst h
  have h2 : d = b := congrArg Prod.snd h
  subst c
  subst d
  change (Y.comp f (Y.id b), Y.comp g (Y.id b)) = (α.hom,Y.id b) at hh
  have hf := congrArg Prod.fst hh
  have hg := congrArg Prod.snd hh
  simp only [Y.comp_id] at hf hg
  rw [hf, hg, Y.comp_id]
  exact Y.comp_id α.hom

theorem pairCrit : PairingFibrationCriterion := by
  intro X Y F G h
  obtain ⟨P⟩ := h
  apply (exactCrit X Y F G).mpr
  let α (a : HomotopyEqObj F G) : CatIso (prodCat Y Y) ((F.obj a.val,G.obj a.val)) (G.obj a.val,G.obj a.val) :=
    ⟨(a.iso.hom,Y.id _),(a.iso.inv,Y.id _), Prod.ext a.iso.hom_inv (Y.id_comp _), Prod.ext a.iso.inv_hom (Y.id_comp _)⟩
  let b (a : HomotopyEqObj F G) := P.liftObj a.val (G.obj a.val,G.obj a.val) (α a)
  let h (a : HomotopyEqObj F G) : (F.obj (b a),G.obj (b a)) = (G.obj a.val,G.obj a.val) := P.liftObj_eq _ _ _
  refine ⟨⟨fun a => ⟨b a,(congrArg Prod.fst (h a)).trans (congrArg Prod.snd (h a)).symm⟩,
    fun a => P.liftIso _ _ (α a), fun a => ?_⟩⟩
  exact transport_pair (h a) _ _ a.iso (P.liftIso_map _ _ (α a))

theorem pullCrit (Z W Y : SmallCat) (k : CatFunctor Z Y) (l : CatFunctor W Y)
    (P : ClovenIsofibration k) :
    Nonempty (IsCatEquiv (eqToHomotopyEq (compFunctor (fstFunctor Z W) k) (compFunctor (sndFunctor Z W) l))) := by
  apply (exactCrit _ _ _ _).mpr
  refine ⟨⟨fun a => ⟨(P.liftObj a.val.1 (l.obj a.val.2) a.iso,a.val.2), P.liftObj_eq _ _ _⟩,
    fun a => ⟨((P.liftIso _ _ a.iso).hom,W.id _),((P.liftIso _ _ a.iso).inv,W.id _),
      Prod.ext (P.liftIso _ _ a.iso).hom_inv (W.id_comp _),Prod.ext (P.liftIso _ _ a.iso).inv_hom (W.id_comp _)⟩,
    fun a => ?_⟩⟩
  change Y.comp (k.map (P.liftIso _ _ a.iso).hom) (eqToIso (P.liftObj_eq _ _ _)).hom =
    Y.comp a.iso.hom (l.map (W.id _))
  exact (P.liftIso_map _ _ a.iso).trans (by rw [l.map_id]; exact (Y.comp_id a.iso.hom).symm)

def idLift : ClovenIsofibration (idFunctor walkingIsoCat) :=
  ⟨fun _ b _ => b, fun _ _ _ => rfl,fun _ _ _ => ⟨(),(),rfl,rfl⟩,fun _ _ _ => rfl⟩

def isoI (a b : Bool) : CatIso walkingIsoCat a b := ⟨(),(),rfl,rfl⟩

theorem noFalse : IsEmpty (ClovenIsofibration falsePoint) :=
  ⟨fun p => Bool.noConfusion (p.liftObj_eq () true (isoI false true))⟩

theorem pullAll : PullbackOneFibrationTheorem := by
  refine ⟨fun Z W Y k l ⟨p⟩ => pullCrit Z W Y k l p, ?_⟩
  refine ⟨walkingIsoCat,unitCat,walkingIsoCat,idFunctor walkingIsoCat,falsePoint,⟨idLift⟩,⟨fun p => ?_⟩,pullCrit _ _ _ _ _ idLift⟩
  let a : CatIso (prodCat walkingIsoCat walkingIsoCat) (false,false) (false,true) :=
    ⟨((),()),((),()),rfl,rfl⟩
  exact Bool.noConfusion (congrArg Prod.snd (p.liftObj_eq (false,()) (false,true) a))

theorem both : BothAcyclicFibrationsCounterexample := by
  let F := idFunctor walkingIsoCat
  let G := swapWalkingIso
  have noObj : IsEmpty (strictEqCat F G).Obj := ⟨fun a => by
    have h : a.val = !a.val := a.eq
    exact (show ∀ x : Bool, x ≠ !x from fun x => by cases x <;> decide) a.val h⟩
  let E : CatFunctor (homotopyEqCat F G) unitCat := ⟨fun _ => (), fun _ => (),fun _ => rfl,fun _ _ => rfl⟩
  let a : HomotopyEqObj F G := ⟨false,isoI false true⟩
  let Q : CatFunctor unitCat (homotopyEqCat F G) := ⟨fun _ => a, fun _ => ⟨(),rfl⟩,fun _ => rfl,fun _ _ => rfl⟩
  refine ⟨⟨⟨F,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩,
    ⟨⟨G,fun x => by cases x <;> rfl,fun x => by cases x <;> rfl,fun _ => rfl,fun _ => rfl⟩⟩,
    ⟨idLift⟩,⟨⟨fun _ b _ => !b,fun _ b _ => by cases b <;> rfl,fun _ _ _ => ⟨(),(),rfl,rfl⟩,fun _ _ _ => rfl⟩⟩,
    ⟨E,⟨⟨Q,⟨fun _ => ⟨⟨(),rfl⟩,⟨(),rfl⟩,rfl,rfl⟩,fun _ => rfl⟩,
    ⟨fun _ => ⟨(),(),rfl,rfl⟩,fun _ => rfl⟩⟩⟩⟩,noObj,⟨fun e => noObj.false (e.inv.obj a)⟩⟩

theorem neither : NeitherFibrationPositiveWitness := by
  refine ⟨unitCat,walkingIsoCat,falsePoint,falsePoint,noFalse,noFalse,(exactCrit _ _ _ _).mpr ?_⟩
  exact ⟨⟨fun a => ⟨a.val,rfl⟩, fun _ => ⟨(),(),rfl,rfl⟩, fun _ => rfl⟩⟩

end OMA.P_mo_242915

theorem OMA.solution : type_of% @OMA.S_mo_242915.main :=
  ⟨OMA.P_mo_242915.exactCrit, OMA.P_mo_242915.pairCrit, OMA.P_mo_242915.pullAll,
    OMA.P_mo_242915.both, OMA.P_mo_242915.neither⟩
