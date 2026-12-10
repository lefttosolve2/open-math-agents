import OMAStatements.S_mo_346405

open OMA.S_mo_346405

/-! ### Helper: Yoneda Isomorphism & Adjunction Naturality -/

private def yonedaIso {C : SmallCat} {X Y : C.Obj}
    (e : ∀ Z, Equiv (C.Hom Z X) (C.Hom Z Y))
    (nat : ∀ {Z' Z} (f : C.Hom Z' Z) (g : C.Hom Z X),
      e Z' (C.comp f g) = C.comp f (e Z g)) : CatIso C X Y where
  hom := e X (C.id X)
  inv := (e Y).symm (C.id Y)
  hom_inv := by
    apply (e X).injective
    rw [nat, (e Y).apply_symm_apply, C.comp_id]
  inv_hom := by
    rw [← nat, C.comp_id, (e Y).apply_symm_apply]

private theorem adjR_symm_nat_left {C : ClosedMonoidalCat} {X' X Y Z : C.Obj}
    (f : C.Hom X' X) (g : C.Hom X (C.homR Y Z)) :
    (C.adjR X' Y Z).symm (C.comp f g) =
      C.comp (C.tensorMap f (C.id Y)) ((C.adjR X Y Z).symm g) := by
  apply (C.adjR X' Y Z).injective
  rw [(C.adjR X' Y Z).apply_symm_apply, C.adjR_nat_left, (C.adjR X Y Z).apply_symm_apply]

private theorem adjL_symm_nat_left {C : ClosedMonoidalCat} {X Y' Y Z : C.Obj}
    (f : C.Hom Y' Y) (g : C.Hom Y (C.homL X Z)) :
    (C.adjL X Y' Z).symm (C.comp f g) =
      C.comp (C.tensorMap (C.id X) f) ((C.adjL X Y Z).symm g) := by
  apply (C.adjL X Y' Z).injective
  rw [(C.adjL X Y' Z).apply_symm_apply, C.adjL_nat_left, (C.adjL X Y Z).apply_symm_apply]

private theorem adjCotensor_symm_nat_left {C : ClosedMonoidalCat} (M : ClosedModule C)
    {d' d e : M.D.Obj} {c : C.Obj}
    (f : M.D.Hom d' d) (g : M.D.Hom d (M.cotensorData.cotensor c e)) :
    (M.cotensorData.adjCotensor d' c e).symm (M.D.comp f g) =
      M.D.comp (M.actMap f (C.id c)) ((M.cotensorData.adjCotensor d c e).symm g) := by
  apply (M.cotensorData.adjCotensor d' c e).injective
  rw [(M.cotensorData.adjCotensor d' c e).apply_symm_apply,
    M.cotensorData.adjCotensor_nat_left,
    (M.cotensorData.adjCotensor d c e).apply_symm_apply]

private theorem adjMap_symm_nat_left {C : ClosedMonoidalCat} (M : ClosedModule C)
    {d e : M.D.Obj} {c' c : C.Obj}
    (f : C.Hom c' c) (g : C.Hom c (M.enrichedHomData.mapObj d e)) :
    (M.enrichedHomData.adjMap d c' e).symm (C.comp f g) =
      M.D.comp (M.actMap (M.D.id d) f) ((M.enrichedHomData.adjMap d c e).symm g) := by
  apply (M.enrichedHomData.adjMap d c' e).injective
  rw [(M.enrichedHomData.adjMap d c' e).apply_symm_apply,
    M.enrichedHomData.adjMap_nat_left,
    (M.enrichedHomData.adjMap d c e).apply_symm_apply]

private theorem modAssoc_inv_nat {C : MonoidalCat} (M : RightModule C)
    {d₁ d₂ : M.D.Obj} {c₁ c₁' c₂ c₂' : C.Obj}
    (f : M.D.Hom d₁ d₂) (g : C.Hom c₁ c₁') (h : C.Hom c₂ c₂') :
    M.D.comp (M.actMap f (C.tensorMap g h)) (M.modAssoc d₂ c₁' c₂').inv =
      M.D.comp (M.modAssoc d₁ c₁ c₂).inv (M.actMap (M.actMap f g) h) := by
  calc
    M.D.comp (M.actMap f (C.tensorMap g h)) (M.modAssoc d₂ c₁' c₂').inv
        = M.D.comp (M.D.id _)
            (M.D.comp (M.actMap f (C.tensorMap g h)) (M.modAssoc d₂ c₁' c₂').inv) := by
          rw [M.D.id_comp]
    _ = M.D.comp (M.D.comp (M.modAssoc d₁ c₁ c₂).inv (M.modAssoc d₁ c₁ c₂).hom)
          (M.D.comp (M.actMap f (C.tensorMap g h)) (M.modAssoc d₂ c₁' c₂').inv) := by
          rw [(M.modAssoc d₁ c₁ c₂).inv_hom]
    _ = M.D.comp (M.modAssoc d₁ c₁ c₂).inv
          (M.D.comp (M.D.comp (M.modAssoc d₁ c₁ c₂).hom (M.actMap f (C.tensorMap g h)))
            (M.modAssoc d₂ c₁' c₂').inv) := by
          rw [M.D.comp_assoc, M.D.comp_assoc]
    _ = M.D.comp (M.modAssoc d₁ c₁ c₂).inv
          (M.D.comp (M.D.comp (M.actMap (M.actMap f g) h) (M.modAssoc d₂ c₁' c₂').hom)
            (M.modAssoc d₂ c₁' c₂').inv) := by
          rw [← M.modAssoc_nat]
    _ = M.D.comp (M.modAssoc d₁ c₁ c₂).inv (M.actMap (M.actMap f g) h) := by
          rw [M.D.comp_assoc, (M.modAssoc d₂ c₁' c₂').hom_inv, M.D.comp_id]

private theorem modUnit_inv_nat {C : MonoidalCat} (M : RightModule C)
    {d₁ d₂ : M.D.Obj} (f : M.D.Hom d₁ d₂) :
    M.D.comp f (M.modUnit d₂).inv =
      M.D.comp (M.modUnit d₁).inv (M.actMap f (C.id C.unit)) := by
  calc
    M.D.comp f (M.modUnit d₂).inv
        = M.D.comp (M.D.comp (M.modUnit d₁).inv (M.modUnit d₁).hom)
            (M.D.comp f (M.modUnit d₂).inv) := by
          rw [(M.modUnit d₁).inv_hom, M.D.id_comp]
    _ = M.D.comp (M.modUnit d₁).inv
          (M.D.comp (M.D.comp (M.modUnit d₁).hom f) (M.modUnit d₂).inv) := by
          rw [M.D.comp_assoc, M.D.comp_assoc]
    _ = M.D.comp (M.modUnit d₁).inv
          (M.D.comp (M.D.comp (M.actMap f (C.id C.unit)) (M.modUnit d₂).hom) (M.modUnit d₂).inv) := by
          rw [← M.modUnit_nat]
    _ = M.D.comp (M.modUnit d₁).inv (M.actMap f (C.id C.unit)) := by
          rw [M.D.comp_assoc, (M.modUnit d₂).hom_inv, M.D.comp_id]

private def precompIsoEquiv {C : SmallCat} {X Y Z : C.Obj} (iso : CatIso C X Y) :
    Equiv (C.Hom Y Z) (C.Hom X Z) where
  toFun := fun g => C.comp iso.hom g
  invFun := fun h => C.comp iso.inv h
  left_inv := fun g => by dsimp only; rw [← C.comp_assoc, iso.inv_hom, C.id_comp]
  right_inv := fun h => by dsimp only; rw [← C.comp_assoc, iso.hom_inv, C.id_comp]

/-! ### Part 1: Cotensor Associativity & Unit Isomorphisms -/

private def cotensorAssocIso {C : ClosedMonoidalCat} (M : ClosedModule C)
    (c₁ c₂ : C.Obj) (e : M.D.Obj) :
    CatIso M.D
      (M.cotensorData.cotensor (C.tensorObj c₁ c₂) e)
      (M.cotensorData.cotensor c₁ (M.cotensorData.cotensor c₂ e)) :=
  yonedaIso
    (fun d =>
      ((M.cotensorData.adjCotensor d (C.tensorObj c₁ c₂) e).symm.trans
        (precompIsoEquiv (M.modAssoc d c₁ c₂))).trans
      ((M.cotensorData.adjCotensor (M.actObj d c₁) c₂ e).trans
        (M.cotensorData.adjCotensor d c₁ (M.cotensorData.cotensor c₂ e))))
    (fun {d' d} f g => by
      change M.cotensorData.adjCotensor d' c₁ _
        (M.cotensorData.adjCotensor (M.actObj d' c₁) c₂ e
          (M.D.comp (M.modAssoc d' c₁ c₂).hom
            ((M.cotensorData.adjCotensor d' (C.tensorObj c₁ c₂) e).symm (M.D.comp f g)))) =
        M.D.comp f (M.cotensorData.adjCotensor d c₁ _
          (M.cotensorData.adjCotensor (M.actObj d c₁) c₂ e
            (M.D.comp (M.modAssoc d c₁ c₂).hom
              ((M.cotensorData.adjCotensor d (C.tensorObj c₁ c₂) e).symm g))))
      rw [adjCotensor_symm_nat_left, ← M.D.comp_assoc, ← C.tensor_id, ← M.modAssoc_nat,
        M.D.comp_assoc, M.cotensorData.adjCotensor_nat_left,
        M.cotensorData.adjCotensor_nat_left])

private def cotensorUnitIso {C : ClosedMonoidalCat} (M : ClosedModule C) (e : M.D.Obj) :
    CatIso M.D (M.cotensorData.cotensor C.unit e) e :=
  yonedaIso
    (fun d =>
      (M.cotensorData.adjCotensor d C.unit e).symm.trans
        (precompIsoEquiv
          { hom := (M.modUnit d).inv
            inv := (M.modUnit d).hom
            hom_inv := (M.modUnit d).inv_hom
            inv_hom := (M.modUnit d).hom_inv }))
    (fun {d' d} f g => by
      change M.D.comp (M.modUnit d').inv
        ((M.cotensorData.adjCotensor d' C.unit e).symm (M.D.comp f g)) =
        M.D.comp f (M.D.comp (M.modUnit d).inv
          ((M.cotensorData.adjCotensor d C.unit e).symm g))
      rw [adjCotensor_symm_nat_left, ← M.D.comp_assoc, ← modUnit_inv_nat, M.D.comp_assoc])

/-! ### Part 2: Enriched Tensor-Hom, Cotensor-Hom & Underlying Hom Recovery -/

private def mapTensorIso {C : ClosedMonoidalCat} (M : ClosedModule C)
    (d e : M.D.Obj) (c : C.Obj) :
    CatIso C.toSmallCat
      (M.enrichedHomData.mapObj (M.actObj d c) e)
      (C.homL c (M.enrichedHomData.mapObj d e)) :=
  yonedaIso
    (fun c' =>
      ((M.enrichedHomData.adjMap (M.actObj d c) c' e).symm.trans
        (precompIsoEquiv
          { hom := (M.modAssoc d c c').inv
            inv := (M.modAssoc d c c').hom
            hom_inv := (M.modAssoc d c c').inv_hom
            inv_hom := (M.modAssoc d c c').hom_inv })).trans
      ((M.enrichedHomData.adjMap d (C.tensorObj c c') e).trans
        (C.adjL c c' (M.enrichedHomData.mapObj d e))))
    (fun {c'' c'} f g => by
      change C.adjL c c'' _
        (M.enrichedHomData.adjMap d (C.tensorObj c c'') e
          (M.D.comp (M.modAssoc d c c'').inv
            ((M.enrichedHomData.adjMap (M.actObj d c) c'' e).symm (C.comp f g)))) =
        C.comp f (C.adjL c c' _
          (M.enrichedHomData.adjMap d (C.tensorObj c c') e
            (M.D.comp (M.modAssoc d c c').inv
              ((M.enrichedHomData.adjMap (M.actObj d c) c' e).symm g))))
      rw [adjMap_symm_nat_left, ← M.D.comp_assoc]
      have hact : M.actMap (M.D.id (M.actObj d c)) f =
          M.actMap (M.actMap (M.D.id d) (C.id c)) f := by
        rw [M.act_id]
      rw [hact, ← modAssoc_inv_nat, M.D.comp_assoc,
        M.enrichedHomData.adjMap_nat_left, C.adjL_nat_left])

private def mapCotensorIso {C : ClosedMonoidalCat} (M : ClosedModule C)
    (d e : M.D.Obj) (c : C.Obj) :
    CatIso C.toSmallCat
      (M.enrichedHomData.mapObj d (M.cotensorData.cotensor c e))
      (C.homR c (M.enrichedHomData.mapObj d e)) :=
  yonedaIso
    (fun c' =>
      (((M.enrichedHomData.adjMap d c' (M.cotensorData.cotensor c e)).symm.trans
        (M.cotensorData.adjCotensor (M.actObj d c') c e).symm).trans
        (precompIsoEquiv
          { hom := (M.modAssoc d c' c).inv
            inv := (M.modAssoc d c' c).hom
            hom_inv := (M.modAssoc d c' c).inv_hom
            inv_hom := (M.modAssoc d c' c).hom_inv })).trans
      ((M.enrichedHomData.adjMap d (C.tensorObj c' c) e).trans
        (C.adjR c' c (M.enrichedHomData.mapObj d e))))
    (fun {c'' c'} f g => by
      change C.adjR c'' c _
        (M.enrichedHomData.adjMap d (C.tensorObj c'' c) e
          (M.D.comp (M.modAssoc d c'' c).inv
            ((M.cotensorData.adjCotensor (M.actObj d c'') c e).symm
              ((M.enrichedHomData.adjMap d c'' (M.cotensorData.cotensor c e)).symm (C.comp f g))))) =
        C.comp f (C.adjR c' c _
          (M.enrichedHomData.adjMap d (C.tensorObj c' c) e
            (M.D.comp (M.modAssoc d c' c).inv
              ((M.cotensorData.adjCotensor (M.actObj d c') c e).symm
                ((M.enrichedHomData.adjMap d c' (M.cotensorData.cotensor c e)).symm g)))))
      rw [adjMap_symm_nat_left, adjCotensor_symm_nat_left, ← M.D.comp_assoc,
        ← modAssoc_inv_nat, M.D.comp_assoc, M.enrichedHomData.adjMap_nat_left, C.adjR_nat_left])

private def underlyingHomEquiv {C : ClosedMonoidalCat} (M : ClosedModule C)
    (d e : M.D.Obj) :
    Equiv (C.Hom C.unit (M.enrichedHomData.mapObj d e)) (M.D.Hom d e) :=
  (M.enrichedHomData.adjMap d C.unit e).symm.trans
    (precompIsoEquiv
      { hom := (M.modUnit d).inv
        inv := (M.modUnit d).hom
        hom_inv := (M.modUnit d).inv_hom
        inv_hom := (M.modUnit d).hom_inv })

/-! ### Part 3: Canonical C-Enriched Unit Laws -/

private theorem enrichedComp_unit_left {C : ClosedMonoidalCat} (M : ClosedModule C)
    (d e : M.D.Obj) :
    C.comp (C.tensorMap (M.enrichedUnit d) (C.id (M.enrichedHomData.mapObj d e)))
      (M.enrichedComp d d e) =
      (C.leftUnitor (M.enrichedHomData.mapObj d e)).hom := by
  apply (M.enrichedHomData.adjMap d (C.tensorObj C.unit (M.enrichedHomData.mapObj d e)) e).symm.injective
  rw [adjMap_symm_nat_left]
  unfold ClosedModule.enrichedComp
  rw [(M.enrichedHomData.adjMap d _ e).symm_apply_apply]
  rw [← M.D.comp_assoc, modAssoc_inv_nat]
  have h1 : M.D.comp (M.actMap (M.D.id d) (M.enrichedUnit d)) (M.mapEv d d) = (M.modUnit d).hom := by
    unfold ClosedModule.mapEv ClosedModule.enrichedUnit
    rw [← adjMap_symm_nat_left, C.comp_id, (M.enrichedHomData.adjMap d C.unit d).symm_apply_apply]
  have h2 : M.D.comp (M.actMap (M.actMap (M.D.id d) (M.enrichedUnit d))
      (C.id (M.enrichedHomData.mapObj d e)))
      (M.actMap (M.mapEv d d) (C.id (M.enrichedHomData.mapObj d e))) =
      M.actMap (M.modUnit d).hom (C.id (M.enrichedHomData.mapObj d e)) := by
    rw [← M.act_comp, h1, C.id_comp]
  rw [M.D.comp_assoc, ← M.D.comp_assoc (M.actMap (M.actMap _ _) _), h2]
  rw [← M.D.comp_assoc, ← M.mod_triangle_left, ← M.D.comp_assoc,
    (M.modAssoc d C.unit (M.enrichedHomData.mapObj d e)).inv_hom, M.D.id_comp]
  unfold ClosedModule.mapEv
  rw [← adjMap_symm_nat_left, C.comp_id]

private theorem enrichedComp_unit_right {C : ClosedMonoidalCat} (M : ClosedModule C)
    (d e : M.D.Obj) :
    C.comp (C.tensorMap (C.id (M.enrichedHomData.mapObj d e)) (M.enrichedUnit e))
      (M.enrichedComp d e e) =
      (C.rightUnitor (M.enrichedHomData.mapObj d e)).hom := by
  apply (M.enrichedHomData.adjMap d (C.tensorObj (M.enrichedHomData.mapObj d e) C.unit) e).symm.injective
  rw [adjMap_symm_nat_left]
  unfold ClosedModule.enrichedComp
  rw [(M.enrichedHomData.adjMap d _ e).symm_apply_apply]
  rw [← M.D.comp_assoc, modAssoc_inv_nat]
  have h1 : M.D.comp (M.actMap (M.D.id e) (M.enrichedUnit e)) (M.mapEv e e) = (M.modUnit e).hom := by
    unfold ClosedModule.mapEv ClosedModule.enrichedUnit
    rw [← adjMap_symm_nat_left, C.comp_id, (M.enrichedHomData.adjMap e C.unit e).symm_apply_apply]
  have h2 : M.D.comp
      (M.actMap (M.actMap (M.D.id d) (C.id (M.enrichedHomData.mapObj d e))) (M.enrichedUnit e))
      (M.actMap (M.mapEv d e) (C.id (M.enrichedHomData.mapObj e e))) =
      M.D.comp (M.actMap (M.mapEv d e) (C.id C.unit))
        (M.actMap (M.D.id e) (M.enrichedUnit e)) := by
    rw [← M.act_comp, ← M.act_comp, M.act_id, M.D.id_comp, M.D.comp_id, C.comp_id, C.id_comp]
  rw [M.D.comp_assoc, ← M.D.comp_assoc (M.actMap (M.actMap _ _) _), h2,
    M.D.comp_assoc, h1, M.modUnit_nat]
  rw [← M.D.comp_assoc, ← M.mod_triangle_right, ← M.D.comp_assoc,
    (M.modAssoc d (M.enrichedHomData.mapObj d e) C.unit).inv_hom, M.D.id_comp]
  unfold ClosedModule.mapEv
  rw [← adjMap_symm_nat_left, C.comp_id]

/-! ### Part 4: Hovey Lemma 4.2.2 (Lifting Equivalences) -/

private theorem comp_cotensorMapR {C : ClosedMonoidalCat} (M : ClosedModule C)
    {d e₁ e₂ : M.D.Obj} {c : C.Obj}
    (g : M.D.Hom (M.actObj d c) e₁) (p : M.D.Hom e₁ e₂) :
    M.D.comp (M.cotensorData.adjCotensor d c e₁ g) (M.cotensorMapR c p) =
      M.cotensorData.adjCotensor d c e₂ (M.D.comp g p) := by
  apply (M.cotensorData.adjCotensor d c e₂).symm.injective
  rw [adjCotensor_symm_nat_left]
  unfold ClosedModule.cotensorMapR
  rw [(M.cotensorData.adjCotensor _ c e₂).symm_apply_apply,
    (M.cotensorData.adjCotensor d c e₂).symm_apply_apply, ← M.D.comp_assoc]
  unfold ClosedModule.cotensorEv
  rw [← adjCotensor_symm_nat_left, M.D.comp_id,
    (M.cotensorData.adjCotensor d c e₁).symm_apply_apply]

private theorem comp_cotensorMapL {C : ClosedMonoidalCat} (M : ClosedModule C)
    {d e : M.D.Obj} {c₁ c₂ : C.Obj}
    (j : C.Hom c₁ c₂) (g : M.D.Hom (M.actObj d c₂) e) :
    M.D.comp (M.cotensorData.adjCotensor d c₂ e g) (M.cotensorMapL j e) =
      M.cotensorData.adjCotensor d c₁ e (M.D.comp (M.actMap (M.D.id d) j) g) := by
  apply (M.cotensorData.adjCotensor d c₁ e).symm.injective
  rw [adjCotensor_symm_nat_left]
  unfold ClosedModule.cotensorMapL
  rw [(M.cotensorData.adjCotensor _ c₁ e).symm_apply_apply,
    (M.cotensorData.adjCotensor d c₁ e).symm_apply_apply, ← M.D.comp_assoc,
    ← M.act_comp, M.D.comp_id, C.id_comp]
  have hswap : M.actMap (M.cotensorData.adjCotensor d c₂ e g) j =
      M.D.comp (M.actMap (M.D.id d) j)
        (M.actMap (M.cotensorData.adjCotensor d c₂ e g) (C.id c₂)) := by
    rw [← M.act_comp, M.D.id_comp, C.comp_id]
  rw [hswap, M.D.comp_assoc]
  unfold ClosedModule.cotensorEv
  rw [← adjCotensor_symm_nat_left, M.D.comp_id,
    (M.cotensorData.adjCotensor d c₂ e).symm_apply_apply]

private theorem comp_mapMapR {C : ClosedMonoidalCat} (M : ClosedModule C)
    {d e₁ e₂ : M.D.Obj} {c : C.Obj}
    (g : M.D.Hom (M.actObj d c) e₁) (p : M.D.Hom e₁ e₂) :
    C.comp (M.enrichedHomData.adjMap d c e₁ g) (M.mapMapR d p) =
      M.enrichedHomData.adjMap d c e₂ (M.D.comp g p) := by
  apply (M.enrichedHomData.adjMap d c e₂).symm.injective
  rw [adjMap_symm_nat_left]
  unfold ClosedModule.mapMapR
  rw [(M.enrichedHomData.adjMap d _ e₂).symm_apply_apply,
    (M.enrichedHomData.adjMap d c e₂).symm_apply_apply, ← M.D.comp_assoc]
  unfold ClosedModule.mapEv
  rw [← adjMap_symm_nat_left, C.comp_id,
    (M.enrichedHomData.adjMap d c e₁).symm_apply_apply]

private theorem comp_mapMapL {C : ClosedMonoidalCat} (M : ClosedModule C)
    {d₁ d₂ e : M.D.Obj} {c : C.Obj}
    (i : M.D.Hom d₁ d₂) (g : M.D.Hom (M.actObj d₂ c) e) :
    C.comp (M.enrichedHomData.adjMap d₂ c e g) (M.mapMapL i e) =
      M.enrichedHomData.adjMap d₁ c e (M.D.comp (M.actMap i (C.id c)) g) := by
  apply (M.enrichedHomData.adjMap d₁ c e).symm.injective
  rw [adjMap_symm_nat_left]
  unfold ClosedModule.mapMapL
  rw [(M.enrichedHomData.adjMap d₁ _ e).symm_apply_apply,
    (M.enrichedHomData.adjMap d₁ c e).symm_apply_apply, ← M.D.comp_assoc,
    ← M.act_comp, M.D.id_comp, C.comp_id]
  have hswap : M.actMap i (M.enrichedHomData.adjMap d₂ c e g) =
      M.D.comp (M.actMap i (C.id c))
        (M.actMap (M.D.id d₂) (M.enrichedHomData.adjMap d₂ c e g)) := by
    rw [← M.act_comp, M.D.comp_id, C.id_comp]
  rw [hswap, M.D.comp_assoc]
  unfold ClosedModule.mapEv
  rw [← adjMap_symm_nat_left, C.comp_id,
    (M.enrichedHomData.adjMap d₂ c e).symm_apply_apply]

private def pushoutToCotensorEquiv {C : ClosedMonoidalCat} (M : ClosedModule C)
    {a b x y : M.D.Obj} {k l : C.Obj}
    (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y) :
    Equiv (M.PushoutProductProblem i j p) (M.PullbackCotensorProblem i j p) where
  toFun := fun prob =>
    { u₁ := M.cotensorData.adjCotensor a l x prob.f₁
      u₂ := M.cotensorData.adjCotensor b k x prob.f₂
      v := M.cotensorData.adjCotensor b l y prob.g
      compat := by
        rw [comp_cotensorMapL, ← M.cotensorData.adjCotensor_nat_left, prob.compat]
      comm₁ := by
        rw [comp_cotensorMapR, ← M.cotensorData.adjCotensor_nat_left, prob.comm₁]
      comm₂ := by
        rw [comp_cotensorMapR, comp_cotensorMapL, prob.comm₂] }
  invFun := fun prob =>
    { f₁ := (M.cotensorData.adjCotensor a l x).symm prob.u₁
      f₂ := (M.cotensorData.adjCotensor b k x).symm prob.u₂
      g := (M.cotensorData.adjCotensor b l y).symm prob.v
      compat := by
        apply (M.cotensorData.adjCotensor a k x).injective
        rw [← comp_cotensorMapL, M.cotensorData.adjCotensor_nat_left,
          (M.cotensorData.adjCotensor a l x).apply_symm_apply,
          (M.cotensorData.adjCotensor b k x).apply_symm_apply, prob.compat]
      comm₁ := by
        apply (M.cotensorData.adjCotensor a l y).injective
        rw [← comp_cotensorMapR, M.cotensorData.adjCotensor_nat_left,
          (M.cotensorData.adjCotensor a l x).apply_symm_apply,
          (M.cotensorData.adjCotensor b l y).apply_symm_apply, prob.comm₁]
      comm₂ := by
        apply (M.cotensorData.adjCotensor b k y).injective
        rw [← comp_cotensorMapR, ← comp_cotensorMapL,
          (M.cotensorData.adjCotensor b k x).apply_symm_apply,
          (M.cotensorData.adjCotensor b l y).apply_symm_apply, prob.comm₂] }
  left_inv := fun prob => by
    cases prob
    simp
  right_inv := fun prob => by
    cases prob
    simp

private def pushoutToCotensorLiftEquiv {C : ClosedMonoidalCat} (M : ClosedModule C)
    {a b x y : M.D.Obj} {k l : C.Obj}
    {i : M.D.Hom a b} {j : C.Hom k l} {p : M.D.Hom x y}
    (prob : M.PushoutProductProblem i j p) :
    Equiv (M.PushoutProductLift prob)
      (M.PullbackCotensorLift (pushoutToCotensorEquiv M i j p prob)) where
  toFun := fun L =>
    { lift := M.cotensorData.adjCotensor b l x L.lift
      left₁ := by rw [← M.cotensorData.adjCotensor_nat_left, L.left₁]; rfl
      left₂ := by rw [comp_cotensorMapL, L.left₂]; rfl
      right := by rw [comp_cotensorMapR, L.right]; rfl }
  invFun := fun L =>
    { lift := (M.cotensorData.adjCotensor b l x).symm L.lift
      left₁ := by
        apply (M.cotensorData.adjCotensor a l x).injective
        rw [M.cotensorData.adjCotensor_nat_left,
          (M.cotensorData.adjCotensor b l x).apply_symm_apply, L.left₁]; rfl
      left₂ := by
        apply (M.cotensorData.adjCotensor b k x).injective
        rw [← comp_cotensorMapL,
          (M.cotensorData.adjCotensor b l x).apply_symm_apply, L.left₂]; rfl
      right := by
        apply (M.cotensorData.adjCotensor b l y).injective
        rw [← comp_cotensorMapR,
          (M.cotensorData.adjCotensor b l x).apply_symm_apply, L.right]; rfl }
  left_inv := fun L => by
    cases L
    simp
  right_inv := fun L => by
    cases L
    simp

private def pushoutToMapEquiv {C : ClosedMonoidalCat} (M : ClosedModule C)
    {a b x y : M.D.Obj} {k l : C.Obj}
    (i : M.D.Hom a b) (j : C.Hom k l) (p : M.D.Hom x y) :
    Equiv (M.PushoutProductProblem i j p) (M.PullbackMapProblem i j p) where
  toFun := fun prob =>
    { w₁ := M.enrichedHomData.adjMap a l x prob.f₁
      w₂ := M.enrichedHomData.adjMap b k x prob.f₂
      z := M.enrichedHomData.adjMap b l y prob.g
      compat := by
        rw [← M.enrichedHomData.adjMap_nat_left, comp_mapMapL, prob.compat]
      comm₁ := by
        rw [comp_mapMapR, comp_mapMapL, prob.comm₁]
      comm₂ := by
        rw [comp_mapMapR, ← M.enrichedHomData.adjMap_nat_left, prob.comm₂] }
  invFun := fun prob =>
    { f₁ := (M.enrichedHomData.adjMap a l x).symm prob.w₁
      f₂ := (M.enrichedHomData.adjMap b k x).symm prob.w₂
      g := (M.enrichedHomData.adjMap b l y).symm prob.z
      compat := by
        apply (M.enrichedHomData.adjMap a k x).injective
        rw [M.enrichedHomData.adjMap_nat_left, ← comp_mapMapL,
          (M.enrichedHomData.adjMap a l x).apply_symm_apply,
          (M.enrichedHomData.adjMap b k x).apply_symm_apply, prob.compat]
      comm₁ := by
        apply (M.enrichedHomData.adjMap a l y).injective
        rw [← comp_mapMapR, ← comp_mapMapL,
          (M.enrichedHomData.adjMap a l x).apply_symm_apply,
          (M.enrichedHomData.adjMap b l y).apply_symm_apply, prob.comm₁]
      comm₂ := by
        apply (M.enrichedHomData.adjMap b k y).injective
        rw [← comp_mapMapR, M.enrichedHomData.adjMap_nat_left,
          (M.enrichedHomData.adjMap b k x).apply_symm_apply,
          (M.enrichedHomData.adjMap b l y).apply_symm_apply, prob.comm₂] }
  left_inv := fun prob => by
    cases prob
    simp
  right_inv := fun prob => by
    cases prob
    simp

private def pushoutToMapLiftEquiv {C : ClosedMonoidalCat} (M : ClosedModule C)
    {a b x y : M.D.Obj} {k l : C.Obj}
    {i : M.D.Hom a b} {j : C.Hom k l} {p : M.D.Hom x y}
    (prob : M.PushoutProductProblem i j p) :
    Equiv (M.PushoutProductLift prob)
      (M.PullbackMapLift (pushoutToMapEquiv M i j p prob)) where
  toFun := fun L =>
    { lift := M.enrichedHomData.adjMap b l x L.lift
      left₁ := by rw [comp_mapMapL, L.left₁]; rfl
      left₂ := by rw [← M.enrichedHomData.adjMap_nat_left, L.left₂]; rfl
      right := by rw [comp_mapMapR, L.right]; rfl }
  invFun := fun L =>
    { lift := (M.enrichedHomData.adjMap b l x).symm L.lift
      left₁ := by
        apply (M.enrichedHomData.adjMap a l x).injective
        rw [← comp_mapMapL,
          (M.enrichedHomData.adjMap b l x).apply_symm_apply, L.left₁]; rfl
      left₂ := by
        apply (M.enrichedHomData.adjMap b k x).injective
        rw [M.enrichedHomData.adjMap_nat_left,
          (M.enrichedHomData.adjMap b l x).apply_symm_apply, L.left₂]; rfl
      right := by
        apply (M.enrichedHomData.adjMap b l y).injective
        rw [← comp_mapMapR,
          (M.enrichedHomData.adjMap b l x).apply_symm_apply, L.right]; rfl }
  left_inv := fun L => by
    cases L
    simp
  right_inv := fun L => by
    cases L
    simp

/-! ### Part 6: Concrete Positive & Independent Negative Witnesses -/

private def boolClosedModule : ClosedModule boolClosedMonoidal where
  D := boolCat
  actObj := boolClosedMonoidal.tensorObj
  actMap := boolClosedMonoidal.tensorMap
  act_id := boolClosedMonoidal.tensor_id
  act_comp := boolClosedMonoidal.tensor_comp
  modAssoc := boolClosedMonoidal.assoc
  modAssoc_nat := boolClosedMonoidal.assoc_nat
  modUnit := boolClosedMonoidal.rightUnitor
  modUnit_nat := boolClosedMonoidal.rightUnitor_nat
  mod_triangle_left := fun _ _ => rfl
  mod_triangle_right := fun _ _ => rfl
  cotensorData :=
    { cotensor := boolClosedMonoidal.homR
      adjCotensor := boolClosedMonoidal.adjR
      adjCotensor_nat_left := boolClosedMonoidal.adjR_nat_left }
  enrichedHomData :=
    { mapObj := boolClosedMonoidal.homL
      adjMap := boolClosedMonoidal.adjL
      adjMap_nat_left := boolClosedMonoidal.adjL_nat_left }

private def boolQuillenModule : QuillenModule boolClosedMonoidal boolModelClasses where
  toClosedModule := boolClosedModule
  MD := boolModelClasses
  pushout_product_cof_cof := fun {a b x y k l} _ _ _ _ _ hp prob => by
    dsimp [boolModelClasses] at hp
    subst hp
    exact ⟨{ lift := prob.g, left₁ := rfl, left₂ := rfl, right := rfl }⟩
  pushout_product_trivCof_cof := fun {a b x y k l} _ _ _ hi _ _ prob => by
    dsimp [boolModelClasses] at hi
    subst hi
    exact ⟨{ lift := prob.f₁, left₁ := rfl, left₂ := rfl, right := rfl }⟩
  pushout_product_cof_trivCof := fun {a b x y k l} _ _ _ _ hj _ prob => by
    dsimp [boolModelClasses] at hj
    subst hj
    exact ⟨{ lift := prob.f₂, left₁ := rfl, left₂ := rfl, right := rfl }⟩

private def discreteBoolCotensor : HasCotensor discreteBoolModule where
  cotensor := fun _ e => e
  adjCotensor := fun _ _ _ => Equiv.refl _
  adjCotensor_nat_left := fun _ _ => rfl

private theorem discreteBoolNoEnrichedHom : IsEmpty (HasEnrichedHom discreteBoolModule) := by
  refine ⟨fun H => ?_⟩
  let m : Bool := H.mapObj false true
  have hle : BoolLe false m := ⟨Or.inl rfl⟩
  have hfalse : discreteBoolCat.Hom false true :=
    (H.adjMap false false true).symm hle
  cases hfalse.down

private def natOrderEnrichedHom : HasEnrichedHom natOrderModule where
  mapObj := fun (n m : Nat) => decide (n ≤ m)
  adjMap := fun (n : Nat) (c : Bool) (m : Nat) =>
    { toFun := fun f =>
        ⟨by
          cases c with
          | false => exact Or.inl rfl
          | true =>
            exact Or.inr (@decide_eq_true (n ≤ m) (Nat.decLe n m) f.down)⟩
      invFun := fun g =>
        ⟨by
          cases c with
          | false => exact Nat.zero_le m
          | true =>
            cases g.down with
            | inl h => cases h
            | inr hd => exact @of_decide_eq_true (n ≤ m) (Nat.decLe n m) hd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  adjMap_nat_left := fun _ _ => rfl

private theorem natOrderNoCotensor : IsEmpty (HasCotensor natOrderModule) := by
  refine ⟨fun H => ?_⟩
  let t : Nat := H.cotensor false (0 : Nat)
  have h0 : natOrderCat.Hom (natOrderModule.actObj (t + 1) false) (0 : Nat) := ⟨Nat.zero_le 0⟩
  have hle : natOrderCat.Hom (t + 1) t := H.adjCotensor (t + 1) false (0 : Nat) h0
  exact Nat.not_succ_le_self t hle.down

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_346405.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C M c₁ c₂ e
    exact ⟨cotensorAssocIso M c₁ c₂ e⟩
  · intro C M e
    exact ⟨cotensorUnitIso M e⟩
  · intro C M d e c
    exact ⟨mapTensorIso M d e c⟩
  · intro C M d e c
    exact ⟨mapCotensorIso M d e c⟩
  · intro C M d e
    exact ⟨underlyingHomEquiv M d e⟩
  · intro C M d e
    exact enrichedComp_unit_left M d e
  · intro C M d e
    exact enrichedComp_unit_right M d e
  · intro C M a b x y k l i j p
    exact ⟨pushoutToCotensorEquiv M i j p, pushoutToMapEquiv M i j p,
      fun prob => ⟨pushoutToCotensorLiftEquiv M prob⟩,
      fun prob => ⟨pushoutToMapLiftEquiv M prob⟩⟩
  · intro C MC Q
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro a b x y k l i j p hi hj hp
      refine ⟨fun prob => ?_, fun prob => ?_⟩
      · let eC := pushoutToCotensorEquiv Q.toClosedModule i j p
        rcases Q.pushout_product_cof_cof i j p hi hj hp (eC.symm prob) with ⟨L⟩
        have hL := (pushoutToCotensorLiftEquiv Q.toClosedModule (eC.symm prob)) L
        rw [eC.apply_symm_apply] at hL
        exact ⟨hL⟩
      · let eM := pushoutToMapEquiv Q.toClosedModule i j p
        rcases Q.pushout_product_cof_cof i j p hi hj hp (eM.symm prob) with ⟨L⟩
        have hL := (pushoutToMapLiftEquiv Q.toClosedModule (eM.symm prob)) L
        rw [eM.apply_symm_apply] at hL
        exact ⟨hL⟩
    · intro a b x y k l i j p hi hj hp
      refine ⟨fun prob => ?_, fun prob => ?_⟩
      · let eC := pushoutToCotensorEquiv Q.toClosedModule i j p
        rcases Q.pushout_product_trivCof_cof i j p hi hj hp (eC.symm prob) with ⟨L⟩
        have hL := (pushoutToCotensorLiftEquiv Q.toClosedModule (eC.symm prob)) L
        rw [eC.apply_symm_apply] at hL
        exact ⟨hL⟩
      · let eM := pushoutToMapEquiv Q.toClosedModule i j p
        rcases Q.pushout_product_trivCof_cof i j p hi hj hp (eM.symm prob) with ⟨L⟩
        have hL := (pushoutToMapLiftEquiv Q.toClosedModule (eM.symm prob)) L
        rw [eM.apply_symm_apply] at hL
        exact ⟨hL⟩
    · intro a b x y k l i j p hi hj hp
      refine ⟨fun prob => ?_, fun prob => ?_⟩
      · let eC := pushoutToCotensorEquiv Q.toClosedModule i j p
        rcases Q.pushout_product_cof_trivCof i j p hi hj hp (eC.symm prob) with ⟨L⟩
        have hL := (pushoutToCotensorLiftEquiv Q.toClosedModule (eC.symm prob)) L
        rw [eC.apply_symm_apply] at hL
        exact ⟨hL⟩
      · let eM := pushoutToMapEquiv Q.toClosedModule i j p
        rcases Q.pushout_product_cof_trivCof i j p hi hj hp (eM.symm prob) with ⟨L⟩
        have hL := (pushoutToMapLiftEquiv Q.toClosedModule (eM.symm prob)) L
        rw [eM.apply_symm_apply] at hL
        exact ⟨hL⟩
  · exact ⟨boolQuillenModule, false, true, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  · exact ⟨⟨discreteBoolCotensor⟩, discreteBoolNoEnrichedHom⟩
  · exact ⟨⟨natOrderEnrichedHom⟩, natOrderNoCotensor⟩
