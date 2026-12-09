import OMAStatements.S_mo_477299

open OMA.S_mo_477299

namespace OMA.P_mo_477299

/-! ### Part 1: Identity and Composition of Double Geometric Morphisms -/

private theorem idDoubleGeomMorphism (C : DoubleCat) :
    Nonempty (DoubleGeomMorphism C C) := by
  refine Nonempty.intro
    { invImg := doubleFunctorId C
      dirImg := doubleFunctorId C
      adj :=
        { vertAdj :=
            { homEquiv := fun _ _ => Equiv.refl _
              nat_left := fun _ _ => rfl
              nat_right := fun _ _ => rfl }
          cellEquiv := fun _ _ _ _ => Equiv.refl _ }
      leftExact := ⟨⟨fun _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h⟩,
                    fun _ _ _ _ _ h => h⟩ }

private theorem compDoubleGeomMorphism {C D E : DoubleCat}
    (M1 : DoubleGeomMorphism C D) (M2 : DoubleGeomMorphism D E) :
    Nonempty (DoubleGeomMorphism C E) := by
  let L := doubleFunctorComp M2.invImg M1.invImg
  let R := doubleFunctorComp M1.dirImg M2.dirImg
  let vAdj : CatAdjunction (vertFunctor L) (vertFunctor R) :=
    { homEquiv := fun X Z =>
        (M2.adj.vertAdj.homEquiv (M1.invImg.obj X) Z).trans
          (M1.adj.vertAdj.homEquiv X (M2.dirImg.obj Z))
      nat_left := fun f g =>
        (congrArg (M1.adj.vertAdj.homEquiv _ _) (M2.adj.vertAdj.nat_left (M1.invImg.vMap f) g)).trans
          (M1.adj.vertAdj.nat_left f _)
      nat_right := fun h g =>
        (congrArg (M1.adj.vertAdj.homEquiv _ _) (M2.adj.vertAdj.nat_right h g)).trans
          (M1.adj.vertAdj.nat_right (M2.dirImg.vMap h) _) }
  let dAdj : DoubleAdjunction L R :=
    { vertAdj := vAdj
      cellEquiv := fun u w f g =>
        (M2.adj.cellEquiv (M1.invImg.hMap u) w f g).trans
          (M1.adj.cellEquiv u (M2.dirImg.hMap w)
            (M2.adj.vertAdj.homEquiv _ _ f) (M2.adj.vertAdj.homEquiv _ _ g)) }
  have hFinLim : PreservesFinLim (vertFunctor L) :=
    ⟨fun T hT => M2.leftExact.1.1 _ (M1.leftExact.1.1 T hT),
     fun A B P p1 p2 hP => M2.leftExact.1.2.1 _ _ _ _ _ (M1.leftExact.1.2.1 A B P p1 p2 hP),
     fun u v Eq e hE => M2.leftExact.1.2.2 _ _ _ _ (M1.leftExact.1.2.2 u v Eq e hE)⟩
  have hTab : PreservesTabulators L := by
    intro A B u T p1 p2 π hT
    have h1 := M1.leftExact.2 u T p1 p2 π hT
    have h2 := M2.leftExact.2 (M1.invImg.hMap u) (M1.invImg.obj T)
      (M1.invImg.vMap p1) (M1.invImg.vMap p2) (M1.invImg.hMap_id T ▸ M1.invImg.cMap π) h1
    exact h2
  exact Nonempty.intro { invImg := L, dirImg := R, adj := dAdj, leftExact := ⟨hFinLim, hTab⟩ }

/-! ### Part 2: Embedding 1-Categorical Geometric Morphisms & Projecting Double Ones -/

private def vertDiscFunctor {C D : Cat} (F : CatFunctor C D) :
    DoubleFunctor (vertDisc C) (vertDisc D) where
  obj := F.obj
  vMap := F.map
  hMap := fun u => ⟨congrArg F.obj u.down⟩
  cMap := fun {A B X Y f g u v} α => by
    cases u with | up hu =>
    cases v with | up hv =>
    subst hu; subst hv
    cases α with | up hα =>
    cases eq_of_heq hα
    exact ⟨HEq.rfl⟩
  vMap_id := F.map_id
  vMap_comp := F.map_comp
  hMap_id := fun _ => rfl
  hMap_comp := fun _ _ => rfl

private theorem liftCatGeomMorphism {C D : Cat} (G : CatGeomMorphism C D) :
    Nonempty (DoubleGeomMorphism (vertDisc C) (vertDisc D)) := by
  let L := vertDiscFunctor G.invImg
  let R := vertDiscFunctor G.dirImg
  let dAdj : DoubleAdjunction L R :=
    { vertAdj := G.adj
      cellEquiv := fun {A B X Y} u v f g =>
        { toFun := fun α => by
            cases u with | up hu =>
            cases v with | up hv =>
            subst hu; subst hv
            cases α with | up hα =>
            cases eq_of_heq hα
            exact ⟨HEq.rfl⟩
          invFun := fun β => by
            cases u with | up hu =>
            cases v with | up hv =>
            subst hu; subst hv
            cases β with | up hβ =>
            have hfg : f = g := (G.adj.homEquiv A X).injective (eq_of_heq hβ)
            subst hfg
            exact ⟨HEq.rfl⟩
          left_inv := fun α => by cases α; exact rfl
          right_inv := fun β => by cases β; exact rfl } }
  have hTab : PreservesTabulators L := by
    intro A B u T p1 p2 π hT
    cases u with | up hu =>
    subst hu
    intro X f g α
    cases α with | up hα =>
    cases eq_of_heq hα
    cases π with | up hπ =>
    have hp : p1 = p2 := eq_of_heq hπ
    subst hp
    rcases hT A (C.id A) (C.id A) ⟨HEq.rfl⟩ with ⟨q, hpq, _, _⟩
    rcases hT T p1 p1 ⟨HEq.rfl⟩ with ⟨_, _, _, huniqT⟩
    have hqp : C.comp q p1 = C.id T := by
      have hqp1 : C.comp p1 (C.comp q p1) = p1 :=
        ((C.comp_assoc p1 q p1).symm.trans (congrArg (fun t => C.comp t p1) hpq)).trans (C.id_comp p1)
      have h1 := huniqT (C.comp q p1) hqp1 hqp1
      have h2 := huniqT (C.id T) (C.comp_id p1) (C.comp_id p1)
      exact h1.trans h2.symm
    have hFpFq : D.comp (G.invImg.map p1) (G.invImg.map q) = D.id (G.invImg.obj A) :=
      (G.invImg.map_comp p1 q).symm.trans ((congrArg G.invImg.map hpq).trans (G.invImg.map_id A))
    have hFqFp : D.comp (G.invImg.map q) (G.invImg.map p1) = D.id (G.invImg.obj T) :=
      (G.invImg.map_comp q p1).symm.trans ((congrArg G.invImg.map hqp).trans (G.invImg.map_id T))
    have hcomp : D.comp (G.invImg.map p1) (D.comp (G.invImg.map q) f) = f :=
      ((D.comp_assoc _ _ _).symm.trans (congrArg (fun t => D.comp t f) hFpFq)).trans (D.id_comp f)
    refine ⟨D.comp (G.invImg.map q) f, hcomp, hcomp, fun h' hh' _ => ?_⟩
    have h1 : D.comp (G.invImg.map q) (D.comp (G.invImg.map p1) h') = D.comp (G.invImg.map q) f :=
      congrArg (D.comp (G.invImg.map q)) hh'
    exact ((D.id_comp h').symm.trans (congrArg (fun t => D.comp t h') hFqFp.symm)).trans
      ((D.comp_assoc _ _ _).trans h1)
  exact Nonempty.intro { invImg := L, dirImg := R, adj := dAdj, leftExact := ⟨G.leftExact, hTab⟩ }

private theorem projectDoubleGeomMorphism {C D : DoubleCat} (M : DoubleGeomMorphism C D) :
    Nonempty (CatGeomMorphism (vertCat C) (vertCat D)) :=
  Nonempty.intro
    { invImg := vertFunctor M.invImg
      dirImg := vertFunctor M.dirImg
      adj := M.adj.vertAdj
      leftExact := M.leftExact.1 }

/-! ### Part 3: Non-Trivial Positive Witness `Δ ⊣ Π` on `relDoubleCat` -/

private def prodDoubleCat (C D : DoubleCat) : DoubleCat where
  Ob := C.Ob × D.Ob
  VHom := fun A B => C.VHom A.1 B.1 × D.VHom A.2 B.2
  HHom := fun A B => C.HHom A.1 B.1 × D.HHom A.2 B.2
  Cell := fun f g u v => C.Cell f.1 g.1 u.1 v.1 × D.Cell f.2 g.2 u.2 v.2
  vId := fun A => (C.vId A.1, D.vId A.2)
  vComp := fun g f => (C.vComp g.1 f.1, D.vComp g.2 f.2)
  vId_comp := fun f => Prod.ext (C.vId_comp f.1) (D.vId_comp f.2)
  vComp_id := fun f => Prod.ext (C.vComp_id f.1) (D.vComp_id f.2)
  vComp_assoc := fun h g f => Prod.ext (C.vComp_assoc h.1 g.1 f.1) (D.vComp_assoc h.2 g.2 f.2)
  hId := fun A => (C.hId A.1, D.hId A.2)
  hComp := fun v u => (C.hComp v.1 u.1, D.hComp v.2 u.2)
  hId_comp := fun u => Prod.ext (C.hId_comp u.1) (D.hId_comp u.2)
  hComp_id := fun u => Prod.ext (C.hComp_id u.1) (D.hComp_id u.2)
  hComp_assoc := fun w v u => Prod.ext (C.hComp_assoc w.1 v.1 u.1) (D.hComp_assoc w.2 v.2 u.2)
  cellVId := fun u => (C.cellVId u.1, D.cellVId u.2)
  cellVComp := fun α β => (C.cellVComp α.1 β.1, D.cellVComp α.2 β.2)
  cellHId := fun f => (C.cellHId f.1, D.cellHId f.2)

private def diagRelFunctor : DoubleFunctor relDoubleCat (prodDoubleCat relDoubleCat relDoubleCat) where
  obj := fun A => (A, A)
  vMap := fun f => (f, f)
  hMap := fun u => (u, u)
  cMap := fun α => (α, α)
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := fun _ => rfl
  hMap_comp := fun _ _ => rfl

private def prodRelFunctor : DoubleFunctor (prodDoubleCat relDoubleCat relDoubleCat) relDoubleCat where
  obj := fun A => A.1 × A.2
  vMap := fun f p => (f.1 p.1, f.2 p.2)
  hMap := fun u p q => u.1 p.1 q.1 ∧ u.2 p.2 q.2
  cMap := fun α => ⟨fun p q ⟨h1, h2⟩ => ⟨α.1.down p.1 q.1 h1, α.2.down p.2 q.2 h2⟩⟩
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := fun _ => by
    funext p q
    exact propext ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  hMap_comp := fun v u => by
    funext p r
    exact propext
      ⟨fun ⟨⟨q1, hu1, hv1⟩, ⟨q2, hu2, hv2⟩⟩ => ⟨(q1, q2), ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩,
       fun ⟨q, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ => ⟨⟨q.1, hu1, hv1⟩, ⟨q.2, hu2, hv2⟩⟩⟩

private theorem rel_non_discrete_and_geom_witness :
    (∃ (A B : relDoubleCat.Ob) (u v : relDoubleCat.HHom A B), u ≠ v) ∧
    ∃ (D : DoubleCat), Nonempty (DoubleGeomMorphism relDoubleCat D) := by
  constructor
  · refine ⟨PUnit, PUnit, (fun _ _ => False), (fun _ _ => True), ?_⟩
    intro h
    have h0 := congrArg (fun r : PUnit → PUnit → Prop => r PUnit.unit PUnit.unit) h
    have hf : False := h0.mpr trivial
    exact hf
  · refine ⟨prodDoubleCat relDoubleCat relDoubleCat, Nonempty.intro ?_⟩
    refine
      { invImg := diagRelFunctor
        dirImg := prodRelFunctor
        adj :=
          { vertAdj :=
              { homEquiv := fun _ _ =>
                  { toFun := fun fg a => (fg.1 a, fg.2 a)
                    invFun := fun h => (fun a => (h a).1, fun a => (h a).2)
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
                nat_left := fun _ _ => rfl
                nat_right := fun _ _ => rfl }
            cellEquiv := fun _ _ _ _ =>
              { toFun := fun α => ⟨fun a b h => ⟨α.1.down a b h, α.2.down a b h⟩⟩
                invFun := fun β => (⟨fun a b h => (β.down a b h).1⟩, ⟨fun a b h => (β.down a b h).2⟩)
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } }
        leftExact := ⟨⟨?_, ?_, ?_⟩, ?_⟩ }
    · intro T hT X
      rcases hT X.1 with ⟨f1, hu1⟩
      rcases hT X.2 with ⟨f2, hu2⟩
      exact ⟨(f1, f2), fun g => Prod.ext (hu1 g.1) (hu2 g.2)⟩
    · intro A B P p1 p2 hP X f g
      rcases hP X.1 f.1 g.1 with ⟨h1, hp1, hq1, hu1⟩
      rcases hP X.2 f.2 g.2 with ⟨h2, hp2, hq2, hu2⟩
      exact ⟨(h1, h2), Prod.ext hp1 hp2, Prod.ext hq1 hq2,
             fun h' h'1 h'2 => Prod.ext (hu1 h'.1 (congrArg Prod.fst h'1) (congrArg Prod.fst h'2))
                                        (hu2 h'.2 (congrArg Prod.snd h'1) (congrArg Prod.snd h'2))⟩
    · intro A B u v E e ⟨hcomm, hE⟩
      refine ⟨Prod.ext hcomm hcomm, fun X h hh => ?_⟩
      rcases hE X.1 h.1 (congrArg Prod.fst hh) with ⟨k1, hk1, hu1⟩
      rcases hE X.2 h.2 (congrArg Prod.snd hh) with ⟨k2, hk2, hu2⟩
      exact ⟨(k1, k2), Prod.ext hk1 hk2,
             fun k' hk' => Prod.ext (hu1 k'.1 (congrArg Prod.fst hk'))
                                    (hu2 k'.2 (congrArg Prod.snd hk'))⟩
    · intro A B u T p1 p2 π hT X f g α
      rcases hT X.1 f.1 g.1 α.1 with ⟨h1, hp1, hq1, hu1⟩
      rcases hT X.2 f.2 g.2 α.2 with ⟨h2, hp2, hq2, hu2⟩
      exact ⟨(h1, h2), Prod.ext hp1 hp2, Prod.ext hq1 hq2,
             fun h' h'1 h'2 => Prod.ext (hu1 h'.1 (congrArg Prod.fst h'1) (congrArg Prod.fst h'2))
                                        (hu2 h'.2 (congrArg Prod.snd h'1) (congrArg Prod.snd h'2))⟩

/-! ### Part 4: Contrast 1 — Double Adjunction Failing Terminal Preservation -/

private def copowerBoolFunctor : DoubleFunctor relDoubleCat relDoubleCat where
  obj := fun A => Bool × A
  vMap := fun f p => (p.1, f p.2)
  hMap := fun u p q => p.1 = q.1 ∧ u p.2 q.2
  cMap := fun α => ⟨fun p q ⟨hb, hu⟩ => ⟨hb, α.down p.2 q.2 hu⟩⟩
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := fun _ => by
    funext p q
    exact propext ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  hMap_comp := fun v u => by
    funext p r
    exact propext
      ⟨fun ⟨hb, b, hu, hv⟩ => ⟨(p.1, b), ⟨rfl, hu⟩, ⟨hb, hv⟩⟩,
       fun ⟨q, ⟨h1, hu⟩, ⟨h2, hv⟩⟩ => ⟨h1.trans h2, q.2, hu, hv⟩⟩

private def squareRelFunctor : DoubleFunctor relDoubleCat relDoubleCat where
  obj := fun A => A × A
  vMap := fun f p => (f p.1, f p.2)
  hMap := fun u p q => u p.1 q.1 ∧ u p.2 q.2
  cMap := fun α => ⟨fun p q ⟨h1, h2⟩ => ⟨α.down p.1 q.1 h1, α.down p.2 q.2 h2⟩⟩
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := fun _ => by
    funext p q
    exact propext ⟨fun ⟨h1, h2⟩ => Prod.ext h1 h2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩
  hMap_comp := fun v u => by
    funext p r
    exact propext
      ⟨fun ⟨⟨q1, hu1, hv1⟩, ⟨q2, hu2, hv2⟩⟩ => ⟨(q1, q2), ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩,
       fun ⟨q, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ => ⟨⟨q.1, hu1, hv1⟩, ⟨q.2, hu2, hv2⟩⟩⟩

private theorem adj_not_geom_contrast :
    ∃ (L R : DoubleFunctor relDoubleCat relDoubleCat),
      Nonempty (DoubleAdjunction L R) ∧ ¬ DoublePreservesFinLim L := by
  refine ⟨copowerBoolFunctor, squareRelFunctor, Nonempty.intro ?_, ?_⟩
  · refine
      { vertAdj :=
          { homEquiv := fun _ _ =>
              { toFun := fun f a => (f (false, a), f (true, a))
                invFun := fun g p => if p.1 then g p.2 |>.2 else g p.2 |>.1
                left_inv := fun f => funext fun ⟨b, a⟩ => by cases b <;> rfl
                right_inv := fun g => funext fun a => rfl }
            nat_left := fun _ _ => rfl
            nat_right := fun _ _ => rfl }
        cellEquiv := fun _ _ _ _ =>
          { toFun := fun α => ⟨fun a b h => ⟨α.down (false, a) (false, b) ⟨rfl, h⟩,
                                            α.down (true, a) (true, b) ⟨rfl, h⟩⟩⟩
            invFun := fun β => ⟨fun ⟨b1, a⟩ ⟨b2, b⟩ ⟨hb, h⟩ => by
              cases hb
              cases b1
              · exact (β.down a b h).1
              · exact (β.down a b h).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } }
  · intro hLex
    have hTerm : IsTerminal (vertCat relDoubleCat) PUnit := fun _ =>
      ⟨fun _ => PUnit.unit, fun _ => funext fun _ => rfl⟩
    have hBoolTerm := hLex.1.1 PUnit hTerm
    rcases hBoolTerm PUnit with ⟨_, huniq⟩
    have h1 := huniq (fun _ => (false, PUnit.unit))
    have h2 := huniq (fun _ => (true, PUnit.unit))
    have heq := congrArg (fun f : PUnit → Bool × PUnit => (f PUnit.unit).1) (h1.trans h2.symm)
    exact Bool.false_ne_true heq

/-! ### Part 5: Contrast 2 — Strict Double Functor Preserving Vertical Finite Limits but Not Tabulators -/

private def indSetDoubleCat : DoubleCat where
  Ob := Type
  VHom := fun A B => A → B
  HHom := fun _ _ => PUnit
  Cell := fun _ _ _ _ => PUnit
  vId := fun _ a => a
  vComp := fun g f a => g (f a)
  vId_comp := fun _ => rfl
  vComp_id := fun _ => rfl
  vComp_assoc := fun _ _ _ => rfl
  hId := fun _ => PUnit.unit
  hComp := fun _ _ => PUnit.unit
  hId_comp := fun _ => rfl
  hComp_id := fun _ => rfl
  hComp_assoc := fun _ _ _ => rfl
  cellVId := fun _ => PUnit.unit
  cellVComp := fun _ _ => PUnit.unit
  cellHId := fun _ => PUnit.unit

private def forgetRelToInd : DoubleFunctor relDoubleCat indSetDoubleCat where
  obj := fun A => A
  vMap := fun f => f
  hMap := fun _ => PUnit.unit
  cMap := fun _ => PUnit.unit
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := fun _ => rfl
  hMap_comp := fun _ _ => rfl

private theorem tabulator_necessity_contrast :
    ∃ (D : DoubleCat) (F : DoubleFunctor relDoubleCat D),
      PreservesFinLim (vertFunctor F) ∧ ¬ PreservesTabulators F := by
  refine ⟨indSetDoubleCat, forgetRelToInd, ⟨fun _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h⟩, ?_⟩
  intro hTab
  let emptyRel : relDoubleCat.HHom PUnit PUnit := fun _ _ => False
  have hEmptyTab : IsTabulator relDoubleCat emptyRel PEmpty
      (fun x => nomatch x) (fun x => nomatch x) ⟨fun x _ _ => nomatch x⟩ := by
    intro X f g α
    refine ⟨fun x => False.elim (α.down x x rfl),
            funext fun x => False.elim (α.down x x rfl),
            funext fun x => False.elim (α.down x x rfl),
            fun h' _ _ => funext fun x => False.elim (α.down x x rfl)⟩
  have hIndTab := hTab emptyRel PEmpty (fun x => nomatch x) (fun x => nomatch x)
    ⟨fun x _ _ => nomatch x⟩ hEmptyTab
  rcases hIndTab PUnit (fun _ => PUnit.unit) (fun _ => PUnit.unit) PUnit.unit with ⟨h, _, _, _⟩
  exact nomatch h PUnit.unit

end OMA.P_mo_477299

theorem OMA.solution : type_of% @OMA.S_mo_477299.main :=
  ⟨⟨OMA.P_mo_477299.idDoubleGeomMorphism, OMA.P_mo_477299.compDoubleGeomMorphism⟩,
   ⟨OMA.P_mo_477299.liftCatGeomMorphism, OMA.P_mo_477299.projectDoubleGeomMorphism⟩,
   OMA.P_mo_477299.rel_non_discrete_and_geom_witness,
   OMA.P_mo_477299.adj_not_geom_contrast,
   OMA.P_mo_477299.tabulator_necessity_contrast⟩
