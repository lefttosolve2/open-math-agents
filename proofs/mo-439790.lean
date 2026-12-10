import OMAStatements.S_mo_439790

namespace OMA.P_mo_439790

open OMA.S_mo_439790

/-! ### Part 1: Categorical Yoneda-Adjunction Homotopy Pushforward Isomorphism -/

private lemma adj_symm_nat_left {C D : Cat.{1}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {X1 X2 : C.Obj} {Y : D.Obj}
    (u : C.Hom X1 X2) (k : C.Hom X2 (R.obj Y)) :
    (adj.homEquiv X1 Y).symm (C.comp k u) =
      D.comp ((adj.homEquiv X2 Y).symm k) (L.map u) := by
  apply (adj.homEquiv X1 Y).injective
  rw [Equiv.apply_symm_apply, adj.nat_left, Equiv.apply_symm_apply]

private lemma adj_symm_nat_right {C D : Cat.{1}} {L : CatFunctor C D} {R : CatFunctor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y1 Y2 : D.Obj}
    (v : D.Hom Y1 Y2) (k : C.Hom X (R.obj Y1)) :
    (adj.homEquiv X Y2).symm (C.comp (R.map v) k) =
      D.comp v ((adj.homEquiv X Y1).symm k) := by
  apply (adj.homEquiv X Y2).injective
  rw [Equiv.apply_symm_apply, adj.nat_right, Equiv.apply_symm_apply]

private lemma subcatNatIso_inv_nat {C D : Cat.{1}} {P : C.Obj → Prop}
    {F G : CatFunctor C D} (η : SubcatNatIso P F G)
    {X Y : C.Obj} (hX : P X) (hY : P Y) (u : C.Hom X Y) :
    D.comp (η.app Y hY).inv (G.map u) = D.comp (F.map u) (η.app X hX).inv := by
  calc
    D.comp (η.app Y hY).inv (G.map u)
      = D.comp (D.comp (η.app Y hY).inv (G.map u)) (D.id (G.obj X)) := (D.comp_id _).symm
    _ = D.comp (D.comp (η.app Y hY).inv (G.map u))
          (D.comp (η.app X hX).hom (η.app X hX).inv) := by rw [(η.app X hX).hom_inv]
    _ = D.comp (η.app Y hY).inv
          (D.comp (D.comp (G.map u) (η.app X hX).hom) (η.app X hX).inv) := by
            rw [D.assoc, D.assoc]
    _ = D.comp (η.app Y hY).inv
          (D.comp (D.comp (η.app Y hY).hom (F.map u)) (η.app X hX).inv) := by
            rw [η.nat hX hY u]
    _ = D.comp (D.comp (D.comp (η.app Y hY).inv (η.app Y hY).hom) (F.map u))
          (η.app X hX).inv := by
            rw [← D.assoc, ← D.assoc]
    _ = D.comp (D.comp (D.id (F.obj Y)) (F.map u)) (η.app X hX).inv := by
            rw [(η.app Y hY).inv_hom]
    _ = D.comp (F.map u) (η.app X hX).inv := by
            rw [D.id_comp]

private def pushHomFwd {DY DX : Cat.{1}} {LC : DY.Obj → Prop}
    {fPull gPull : CatFunctor DY DX} {RfPush RgPush : CatFunctor DX DY}
    (adjF : Adjunction fPull RfPush) (adjG : Adjunction gPull RgPush)
    (η : SubcatNatIso LC fPull gPull)
    (F : DY.Obj) (hF : LC F) (E : DX.Obj)
    (u : DY.Hom F (RfPush.obj E)) : DY.Hom F (RgPush.obj E) :=
  (adjG.homEquiv F E) (DX.comp ((adjF.homEquiv F E).symm u) (η.app F hF).inv)

private def pushHomBwd {DY DX : Cat.{1}} {LC : DY.Obj → Prop}
    {fPull gPull : CatFunctor DY DX} {RfPush RgPush : CatFunctor DX DY}
    (adjF : Adjunction fPull RfPush) (adjG : Adjunction gPull RgPush)
    (η : SubcatNatIso LC fPull gPull)
    (F : DY.Obj) (hF : LC F) (E : DX.Obj)
    (v : DY.Hom F (RgPush.obj E)) : DY.Hom F (RfPush.obj E) :=
  (adjF.homEquiv F E) (DX.comp ((adjG.homEquiv F E).symm v) (η.app F hF).hom)

private lemma pushHomFwd_bwd {DY DX : Cat.{1}} {LC : DY.Obj → Prop}
    {fPull gPull : CatFunctor DY DX} {RfPush RgPush : CatFunctor DX DY}
    (adjF : Adjunction fPull RfPush) (adjG : Adjunction gPull RgPush)
    (η : SubcatNatIso LC fPull gPull)
    (F : DY.Obj) (hF : LC F) (E : DX.Obj)
    (v : DY.Hom F (RgPush.obj E)) :
    pushHomFwd adjF adjG η F hF E (pushHomBwd adjF adjG η F hF E v) = v := by
  unfold pushHomFwd pushHomBwd
  rw [Equiv.symm_apply_apply, DX.assoc, (η.app F hF).hom_inv, DX.comp_id,
    Equiv.apply_symm_apply]

private lemma pushHomBwd_fwd {DY DX : Cat.{1}} {LC : DY.Obj → Prop}
    {fPull gPull : CatFunctor DY DX} {RfPush RgPush : CatFunctor DX DY}
    (adjF : Adjunction fPull RfPush) (adjG : Adjunction gPull RgPush)
    (η : SubcatNatIso LC fPull gPull)
    (F : DY.Obj) (hF : LC F) (E : DX.Obj)
    (u : DY.Hom F (RfPush.obj E)) :
    pushHomBwd adjF adjG η F hF E (pushHomFwd adjF adjG η F hF E u) = u := by
  unfold pushHomFwd pushHomBwd
  rw [Equiv.symm_apply_apply, DX.assoc, (η.app F hF).inv_hom, DX.comp_id,
    Equiv.apply_symm_apply]

private lemma pushHomFwd_nat_left {DY DX : Cat.{1}} {LC : DY.Obj → Prop}
    {fPull gPull : CatFunctor DY DX} {RfPush RgPush : CatFunctor DX DY}
    (adjF : Adjunction fPull RfPush) (adjG : Adjunction gPull RgPush)
    (η : SubcatNatIso LC fPull gPull)
    {F1 F2 : DY.Obj} (h1 : LC F1) (h2 : LC F2) (E : DX.Obj)
    (w : DY.Hom F1 F2) (u : DY.Hom F2 (RfPush.obj E)) :
    pushHomFwd adjF adjG η F1 h1 E (DY.comp u w) =
      DY.comp (pushHomFwd adjF adjG η F2 h2 E u) w := by
  unfold pushHomFwd
  rw [adj_symm_nat_left adjF w u, DX.assoc, ← subcatNatIso_inv_nat η h1 h2 w,
    ← DX.assoc, adjG.nat_left]

private lemma pushHomBwd_nat_left {DY DX : Cat.{1}} {LC : DY.Obj → Prop}
    {fPull gPull : CatFunctor DY DX} {RfPush RgPush : CatFunctor DX DY}
    (adjF : Adjunction fPull RfPush) (adjG : Adjunction gPull RgPush)
    (η : SubcatNatIso LC fPull gPull)
    {F1 F2 : DY.Obj} (h1 : LC F1) (h2 : LC F2) (E : DX.Obj)
    (w : DY.Hom F1 F2) (v : DY.Hom F2 (RgPush.obj E)) :
    pushHomBwd adjF adjG η F1 h1 E (DY.comp v w) =
      DY.comp (pushHomBwd adjF adjG η F2 h2 E v) w := by
  unfold pushHomBwd
  rw [adj_symm_nat_left adjG w v, DX.assoc, ← η.nat h1 h2 w,
    ← DX.assoc, adjF.nat_left]

private lemma pushHomFwd_nat_right {DY DX : Cat.{1}} {LC : DY.Obj → Prop}
    {fPull gPull : CatFunctor DY DX} {RfPush RgPush : CatFunctor DX DY}
    (adjF : Adjunction fPull RfPush) (adjG : Adjunction gPull RgPush)
    (η : SubcatNatIso LC fPull gPull)
    (F : DY.Obj) (hF : LC F) {E1 E2 : DX.Obj}
    (v : DX.Hom E1 E2) (u : DY.Hom F (RfPush.obj E1)) :
    pushHomFwd adjF adjG η F hF E2 (DY.comp (RfPush.map v) u) =
      DY.comp (RgPush.map v) (pushHomFwd adjF adjG η F hF E1 u) := by
  unfold pushHomFwd
  rw [adj_symm_nat_right adjF v u, DX.assoc, adjG.nat_right]

private theorem prove_part1 : part1_yoneda_homotopy_pushforward_iso := by
  intro DY DX LC fPull gPull RfPush RgPush adjF adjG η
  refine ⟨fun E hf hg =>
    { hom := pushHomFwd adjF adjG η (RfPush.obj E) hf E (DY.id (RfPush.obj E))
      inv := pushHomBwd adjF adjG η (RgPush.obj E) hg E (DY.id (RgPush.obj E))
      hom_inv := by
        rw [← pushHomFwd_nat_left adjF adjG η hg hf E _ (DY.id (RfPush.obj E)),
          DY.id_comp, pushHomFwd_bwd]
      inv_hom := by
        rw [← pushHomBwd_nat_left adjF adjG η hf hg E _ (DY.id (RgPush.obj E)),
          DY.id_comp, pushHomBwd_fwd] }, ?_⟩
  intro E1 E2 u hf1 hg1 hf2 hg2
  dsimp only
  calc
    DY.comp (pushHomFwd adjF adjG η (RfPush.obj E2) hf2 E2 (DY.id (RfPush.obj E2))) (RfPush.map u)
      = pushHomFwd adjF adjG η (RfPush.obj E1) hf1 E2
          (DY.comp (DY.id (RfPush.obj E2)) (RfPush.map u)) :=
        (pushHomFwd_nat_left adjF adjG η hf1 hf2 E2 (RfPush.map u) (DY.id (RfPush.obj E2))).symm
    _ = pushHomFwd adjF adjG η (RfPush.obj E1) hf1 E2
          (DY.comp (RfPush.map u) (DY.id (RfPush.obj E1))) := by
        rw [DY.id_comp, DY.comp_id]
    _ = DY.comp (RgPush.map u)
          (pushHomFwd adjF adjG η (RfPush.obj E1) hf1 E1 (DY.id (RfPush.obj E1))) :=
        pushHomFwd_nat_right adjF adjG η (RfPush.obj E1) hf1 u (DY.id (RfPush.obj E1))

/-! ### Part 2: Homotopy Invariance of Pullback on Local Systems -/

private lemma pgHomotopy_inv_nat {X Y : PathGroupoid} {f g : PGMap X Y}
    (H : PGHomotopy f g) {x y : X.Pt} (p : X.Path x y) :
    Y.trans (g.mapPath p) (Y.symm (H.track y)) =
      Y.trans (Y.symm (H.track x)) (f.mapPath p) := by
  calc
    Y.trans (g.mapPath p) (Y.symm (H.track y))
      = Y.trans (Y.refl (g.pt x)) (Y.trans (g.mapPath p) (Y.symm (H.track y))) :=
          (Y.refl_trans _).symm
    _ = Y.trans (Y.trans (Y.symm (H.track x)) (H.track x))
          (Y.trans (g.mapPath p) (Y.symm (H.track y))) := by rw [Y.symm_trans]
    _ = Y.trans (Y.symm (H.track x))
          (Y.trans (Y.trans (H.track x) (g.mapPath p)) (Y.symm (H.track y))) := by
          rw [Y.trans_assoc, ← Y.trans_assoc (H.track x)]
    _ = Y.trans (Y.symm (H.track x))
          (Y.trans (Y.trans (f.mapPath p) (H.track y)) (Y.symm (H.track y))) := by
          rw [H.nat p]
    _ = Y.trans (Y.symm (H.track x))
          (Y.trans (f.mapPath p) (Y.trans (H.track y) (Y.symm (H.track y)))) := by
          rw [Y.trans_assoc]
    _ = Y.trans (Y.symm (H.track x)) (Y.trans (f.mapPath p) (Y.refl (f.pt y))) := by
          rw [Y.trans_symm]
    _ = Y.trans (Y.symm (H.track x)) (f.mapPath p) := by
          rw [Y.trans_refl]

private theorem prove_part2 : part2_homotopy_invariance_of_pullback_on_local_systems := by
  intro X Y Coeff f g H E
  let toHom : LocalSystemHom (pullbackLocalSys f E) (pullbackLocalSys g E) :=
    { atPt := fun x => E.transport (H.track x)
      comm := fun {x y} p => by
        change Coeff.comp (E.transport (H.track y)) (E.transport (f.mapPath p)) =
          Coeff.comp (E.transport (g.mapPath p)) (E.transport (H.track x))
        rw [← E.transport_trans, H.nat p, E.transport_trans] }
  let invHom : LocalSystemHom (pullbackLocalSys g E) (pullbackLocalSys f E) :=
    { atPt := fun x => E.transport (Y.symm (H.track x))
      comm := fun {x y} p => by
        change Coeff.comp (E.transport (Y.symm (H.track y))) (E.transport (g.mapPath p)) =
          Coeff.comp (E.transport (f.mapPath p)) (E.transport (Y.symm (H.track x)))
        rw [← E.transport_trans, pgHomotopy_inv_nat H p, E.transport_trans] }
  refine ⟨toHom, invHom, fun _ => rfl, ?_, ?_, ?_⟩
  · intro x
    change Coeff.comp (E.transport (Y.symm (H.track x))) (E.transport (H.track x)) =
      Coeff.id (E.stalk (f.pt x))
    rw [← E.transport_trans, Y.trans_symm, E.transport_refl]
  · intro x
    change Coeff.comp (E.transport (H.track x)) (E.transport (Y.symm (H.track x))) =
      Coeff.id (E.stalk (g.pt x))
    rw [← E.transport_trans, Y.symm_trans, E.transport_refl]
  · intro E2 u x
    exact u.comm (H.track x)

/-! ### Part 3: Concrete Positive and Negative Witnesses -/

private def boolConnectedPG : PathGroupoid where
  Pt := Bool
  Path _ _ := PUnit
  refl _ := PUnit.unit
  trans _ _ := PUnit.unit
  symm _ := PUnit.unit
  refl_trans _ := rfl
  trans_refl _ := rfl
  trans_assoc _ _ _ := rfl
  symm_trans _ := rfl
  trans_symm _ := rfl

private def pgIdBool : PGMap boolConnectedPG boolConnectedPG where
  pt b := b
  mapPath _ := PUnit.unit
  map_refl _ := rfl
  map_trans _ _ := rfl

private def pgNotBool : PGMap boolConnectedPG boolConnectedPG where
  pt b := !b
  mapPath _ := PUnit.unit
  map_refl _ := rfl
  map_trans _ _ := rfl

private def pgHomotopyIdNot : PGHomotopy pgIdBool pgNotBool where
  track _ := PUnit.unit
  nat _ := rfl

private def constIntLocalSys : LocalSystem boolConnectedPG rawAbCat where
  stalk _ := intAbGrp
  transport _ := rawAbCat.id intAbGrp
  transport_refl _ := rfl
  transport_trans _ _ := rfl

private def adjStalkSkyFalse : Adjunction (stalkFunctor false) (skyscraperFunctor false) where
  homEquiv _ _ :=
    { toFun := fun u b =>
        match b with
        | false => u
        | true => ⟨fun _ => PUnit.unit⟩
      invFun := fun v => v false
      left_inv := fun _ => rfl
      right_inv := fun _ =>
        funext fun b =>
          match b with
          | false => rfl
          | true => rfl }
  nat_left _ _ :=
    funext fun b =>
      match b with
      | false => rfl
      | true => rfl
  nat_right _ _ :=
    funext fun b =>
      match b with
      | false => rfl
      | true => rfl

private def adjStalkSkyTrue : Adjunction (stalkFunctor true) (skyscraperFunctor true) where
  homEquiv _ _ :=
    { toFun := fun u b =>
        match b with
        | false => ⟨fun _ => PUnit.unit⟩
        | true => u
      invFun := fun v => v true
      left_inv := fun _ => rfl
      right_inv := fun _ =>
        funext fun b =>
          match b with
          | false => rfl
          | true => rfl }
  nat_left _ _ :=
    funext fun b =>
      match b with
      | false => rfl
      | true => rfl
  nat_right _ _ :=
    funext fun b =>
      match b with
      | false => rfl
      | true => rfl

private lemma no_iso_int_zero (iso : CatIso rawAbCat intAbGrp zeroAbGrp) : False := by
  have h0 : iso.inv.fn (iso.hom.fn (0 : Int)) = (0 : Int) :=
    congrFun (congrArg AbHom.fn iso.inv_hom) (0 : Int)
  have h1 : iso.inv.fn (iso.hom.fn (1 : Int)) = (1 : Int) :=
    congrFun (congrArg AbHom.fn iso.inv_hom) (1 : Int)
  have heq : iso.hom.fn (0 : Int) = iso.hom.fn (1 : Int) := rfl
  rw [heq] at h0
  have h01 : (0 : Int) = (1 : Int) := Eq.trans h0.symm h1
  exact absurd h01 (by decide : ¬((0 : Int) = (1 : Int)))

private lemma no_iso_zero_int (iso : CatIso rawAbCat zeroAbGrp intAbGrp) : False :=
  no_iso_int_zero ⟨iso.inv, iso.hom, iso.inv_hom, iso.hom_inv⟩

private theorem prove_part3 : part3_concrete_positive_and_negative_witnesses := by
  constructor
  · -- (3A) Concrete positive witness
    rcases prove_part2 boolConnectedPG boolConnectedPG rawAbCat
      pgIdBool pgNotBool pgHomotopyIdNot constIntLocalSys with
      ⟨toHom, invHom, htrack, hinv, hhom, _⟩
    refine ⟨boolConnectedPG, pgIdBool, pgNotBool, pgHomotopyIdNot, constIntLocalSys,
      rfl, ?_, toHom, invHom, htrack, hinv, hhom⟩
    intro heq
    have hft : false = true := congrFun heq false
    exact Bool.noConfusion hft
  · -- (3B) Sharpness of the submersion / local-constancy hypothesis
    refine ⟨⟨adjStalkSkyFalse⟩, ⟨adjStalkSkyTrue⟩, ?_, ?_, ?_, ?_⟩
    · intro F hF
      rcases hF with ⟨iso⟩
      let eMid : rawAbCat.Hom (F false) intAbGrp ≃ rawAbCat.Hom (F true) intAbGrp :=
        { toFun := fun u => rawAbCat.comp u iso.inv
          invFun := fun v => rawAbCat.comp v iso.hom
          left_inv := fun u =>
            Eq.trans (rawAbCat.assoc u iso.inv iso.hom)
              (Eq.trans (congrArg (rawAbCat.comp u) iso.inv_hom) (rawAbCat.comp_id u))
          right_inv := fun v =>
            Eq.trans (rawAbCat.assoc v iso.hom iso.inv)
              (Eq.trans (congrArg (rawAbCat.comp v) iso.hom_inv) (rawAbCat.comp_id v)) }
      exact ⟨((adjStalkSkyFalse.homEquiv F intAbGrp).symm.trans eMid).trans
        (adjStalkSkyTrue.homEquiv F intAbGrp)⟩
    · rintro ⟨iso⟩
      exact no_iso_int_zero iso
    · rintro ⟨iso⟩
      exact no_iso_zero_int iso
    · refine ⟨fun iso => ?_⟩
      exact no_iso_int_zero
        { hom := iso.hom false
          inv := iso.inv false
          hom_inv := congrFun iso.hom_inv false
          inv_hom := congrFun iso.inv_hom false }

end OMA.P_mo_439790

theorem OMA.solution : type_of% @OMA.S_mo_439790.main :=
  ⟨OMA.P_mo_439790.prove_part1, OMA.P_mo_439790.prove_part2, OMA.P_mo_439790.prove_part3⟩
