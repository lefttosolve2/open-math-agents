import OMAStatements.S_mo_354628

open OMA.S_mo_354628

/-! ### Part 1 & 2: General categorical lemmas for mates and adjoint equivalences -/

private theorem natIso_inv_naturality {C D : Cat} {F G : Functor C D}
    (α : NatIso F G) {x y : C.Obj} (f : C.Hom x y) :
    D.comp (G.map f) (α.inv y) = D.comp (α.inv x) (F.map f) := by
  calc
    D.comp (G.map f) (α.inv y)
        = D.comp (D.id (G.obj x)) (D.comp (G.map f) (α.inv y)) := (D.id_comp _).symm
    _ = D.comp (D.comp (α.inv x) (α.hom x)) (D.comp (G.map f) (α.inv y)) := by rw [α.inv_hom]
    _ = D.comp (α.inv x) (D.comp (D.comp (α.hom x) (G.map f)) (α.inv y)) := by
          rw [D.comp_assoc, D.comp_assoc]
    _ = D.comp (α.inv x) (D.comp (D.comp (F.map f) (α.hom y)) (α.inv y)) := by
          rw [← α.naturality f]
    _ = D.comp (α.inv x) (D.comp (F.map f) (D.comp (α.hom y) (α.inv y))) := by
          rw [D.comp_assoc]
    _ = D.comp (α.inv x) (D.comp (F.map f) (D.id (F.obj y))) := by rw [α.hom_inv]
    _ = D.comp (α.inv x) (F.map f) := by rw [D.comp_id]

private theorem counit_naturality {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {E E' : D.Obj} (g : D.Hom E E') :
    D.comp (L.map (R.map g)) (adj.counit E') = D.comp (adj.counit E) g := by
  apply (adj.homEquiv (R.obj E) E').injective
  rw [adj.nat_left, adj.nat_right]
  dsimp only [Adjunction.counit]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, C.comp_id, C.id_comp]

private theorem isIso_comp {C : Cat} {x y z : C.Obj} {f : C.Hom x y} {g : C.Hom y z}
    (hf : IsIso f) (hg : IsIso g) : IsIso (C.comp f g) := by
  rcases hf with ⟨f', hff', hf'f⟩
  rcases hg with ⟨g', hgg', hg'g⟩
  refine ⟨C.comp g' f', ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g g' f', hgg', C.id_comp, hff']
  · rw [C.comp_assoc, ← C.comp_assoc f' f g, hf'f, C.id_comp, hg'g]

private theorem isIso_map {C D : Cat} (F : Functor C D) {x y : C.Obj} {f : C.Hom x y}
    (hf : IsIso f) : IsIso (F.map f) := by
  rcases hf with ⟨g, hfg, hgf⟩
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, hfg, F.map_id]
  · rw [← F.map_comp, hgf, F.map_id]

private theorem isIso_homEquiv_of_isAdjointEquiv {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) (hEq : IsAdjointEquiv adj)
    {x : C.Obj} {y : D.Obj} {h : D.Hom (L.obj x) y} (hh : IsIso h) :
    IsIso (adj.homEquiv x y h) := by
  have hfact : adj.homEquiv x y h = C.comp (adj.unit x) (R.map h) := by
    dsimp only [Adjunction.unit]
    rw [← adj.nat_right, D.id_comp]
  rw [hfact]
  exact isIso_comp (hEq.1 x) (isIso_map R hh)

/-! ### Part 3: Concrete Smooth Finite Étale Model (`PtdSet ⇄ CompleteSupLat`) -/

private theorem bot_le (L : CompleteSupLat) (x : L.ty) : L.le L.bot x :=
  L.sup_le _ x fun _ h => False.elim h

private theorem supLatHom_bot {L M : CompleteSupLat} (f : SupLatHom L M) :
    f.val L.bot = M.bot := by
  dsimp only [CompleteSupLat.bot]
  rw [f.property]
  exact M.le_antisymm
    (M.sup_le _ _ fun _ ⟨_, h, _⟩ => False.elim h)
    (M.sup_le _ _ fun _ h => False.elim h)

private def powPtdFunctor : Functor PtdSetCat SupLatCat where
  obj := powPtdObj
  map := fun {A B} f =>
    ⟨fun S => ⟨fun b => b = B.pt ∨ ∃ a, S.val a ∧ f.val a = b, Or.inl rfl⟩,
     fun P => by
       apply (powPtdObj B).le_antisymm
       · intro b hb
         rcases hb with rfl | ⟨a, ha, rfl⟩
         · exact Or.inl rfl
         · rcases ha with rfl | ⟨S, hPS, hSa⟩
           · exact Or.inl f.property
           · exact Or.inr ⟨⟨fun b => b = B.pt ∨ ∃ a, S.val a ∧ f.val a = b, Or.inl rfl⟩,
               ⟨S, hPS, rfl⟩, Or.inr ⟨a, hSa, rfl⟩⟩
       · intro b hb
         rcases hb with rfl | ⟨_, ⟨S, hPS, rfl⟩, hSb⟩
         · exact Or.inl rfl
         · rcases hSb with rfl | ⟨a, hSa, rfl⟩
           · exact Or.inl rfl
           · exact Or.inr ⟨a, Or.inr ⟨S, hPS, hSa⟩, rfl⟩⟩
  map_id := fun A => by
    apply Subtype.ext
    funext S
    apply (powPtdObj A).le_antisymm
    · intro a ha
      rcases ha with rfl | ⟨a', ha', rfl⟩
      · exact S.property
      · exact ha'
    · intro a ha
      exact Or.inr ⟨a, ha, rfl⟩
  map_comp := fun {A B C} f g => by
    apply Subtype.ext
    funext S
    apply (powPtdObj C).le_antisymm
    · intro c hc
      rcases hc with rfl | ⟨a, ha, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨f.val a, Or.inr ⟨a, ha, rfl⟩, rfl⟩
    · intro c hc
      rcases hc with rfl | ⟨b, hb, rfl⟩
      · exact Or.inl rfl
      · rcases hb with rfl | ⟨a, ha, rfl⟩
        · exact Or.inl g.property
        · exact Or.inr ⟨a, ha, rfl⟩

private def forgetSupLat : Functor SupLatCat PtdSetCat where
  obj := fun L => ⟨L.ty, L.bot⟩
  map := fun f => ⟨f.val, supLatHom_bot f⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def ptdSingleton (A : PtdSet) (a : A.ty) : (powPtdObj A).ty :=
  ⟨fun x => x = a ∨ x = A.pt, Or.inr rfl⟩

private def powAdj : Adjunction powPtdFunctor forgetSupLat where
  homEquiv := fun A L =>
    { toFun := fun h =>
        ⟨fun a => h.val (ptdSingleton A a), by
          have hbot : ptdSingleton A A.pt = (powPtdObj A).bot := by
            apply (powPtdObj A).le_antisymm
            · intro x hx
              rcases hx with rfl | rfl <;> exact Or.inl rfl
            · intro x hx
              rcases hx with rfl | ⟨_, hF, _⟩
              · exact Or.inr rfl
              · exact False.elim hF
          exact (congrArg h.val hbot).trans (supLatHom_bot h)⟩
      invFun := fun g =>
        ⟨fun S => L.sup (fun l => ∃ a, S.val a ∧ g.val a = l), fun P => by
          apply L.le_antisymm
          · refine L.sup_le _ _ fun l hl => ?_
            rcases hl with ⟨a, ha, rfl⟩
            rcases ha with rfl | ⟨S, hPS, hSa⟩
            · rw [g.property]; exact bot_le L _
            · exact L.le_trans (L.le_sup _ (g.val a) ⟨a, hSa, rfl⟩)
                (L.le_sup _ _ ⟨S, hPS, rfl⟩)
          · refine L.sup_le _ _ fun l hl => ?_
            rcases hl with ⟨S, hPS, rfl⟩
            exact L.sup_le _ _ fun l' hl' => by
              rcases hl' with ⟨a, hSa, rfl⟩
              exact L.le_sup _ (g.val a) ⟨a, Or.inr ⟨S, hPS, hSa⟩, rfl⟩⟩
      left_inv := fun h => by
        apply Subtype.ext
        funext S
        have hS : S = (powPtdObj A).sup (fun T => ∃ a, S.val a ∧ T = ptdSingleton A a) := by
          apply (powPtdObj A).le_antisymm
          · intro a ha
            exact Or.inr ⟨ptdSingleton A a, ⟨a, ha, rfl⟩, Or.inl rfl⟩
          · intro a ha
            rcases ha with rfl | ⟨_, ⟨a', ha', rfl⟩, hmem⟩
            · exact S.property
            · rcases hmem with rfl | rfl
              · exact ha'
              · exact S.property
        have h2 : h.val S = L.sup (fun y => ∃ T, (∃ a, S.val a ∧ T = ptdSingleton A a) ∧ h.val T = y) :=
          (congrArg h.val hS).trans (h.property _)
        refine Eq.trans ?_ h2.symm
        apply L.le_antisymm
        · exact L.sup_le _ _ fun l ⟨a, ha, hEq⟩ =>
            L.le_sup _ l ⟨ptdSingleton A a, ⟨a, ha, rfl⟩, hEq⟩
        · exact L.sup_le _ _ fun l ⟨_, ⟨a, ha, rfl⟩, hEq⟩ =>
            L.le_sup _ l ⟨a, ha, hEq⟩
      right_inv := fun g => by
        apply Subtype.ext
        funext a
        apply L.le_antisymm
        · refine L.sup_le _ _ fun l hl => ?_
          rcases hl with ⟨x, hx, rfl⟩
          rcases hx with rfl | rfl
          · exact L.le_refl _
          · rw [g.property]; exact bot_le L _
        · exact L.le_sup _ (g.val a) ⟨a, Or.inl rfl, rfl⟩ }
  nat_left := fun {A' A} {L} f g => by
    apply Subtype.ext
    funext a'
    dsimp only [PtdSetCat, SupLatCat, powPtdFunctor, forgetSupLat, Equiv.coe_fn_mk]
    have hmap : (powPtdFunctor.map f).val (ptdSingleton A' a') = ptdSingleton A (f.val a') := by
      apply (powPtdObj A).le_antisymm
      · intro a ha
        rcases ha with rfl | ⟨x, hx, rfl⟩
        · exact Or.inr rfl
        · rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr f.property
      · intro a ha
        rcases ha with rfl | rfl
        · exact Or.inr ⟨a', Or.inl rfl, rfl⟩
        · exact Or.inl rfl
    exact congrArg g.val hmap
  nat_right := fun _ _ => rfl

private def prodAdj {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) : Adjunction (prodFunctor L) (prodFunctor R) where
  homEquiv := fun x y =>
    { toFun := fun fg => (adj.homEquiv x.1 y.1 fg.1, adj.homEquiv x.2 y.2 fg.2)
      invFun := fun fg => ((adj.homEquiv x.1 y.1).symm fg.1, (adj.homEquiv x.2 y.2).symm fg.2)
      left_inv := fun _ => Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
      right_inv := fun _ => Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _) }
  nat_left := fun f g => Prod.ext (adj.nat_left f.1 g.1) (adj.nat_left f.2 g.2)
  nat_right := fun g h => Prod.ext (adj.nat_right g.1 h.1) (adj.nat_right g.2 h.2)

private def diagPtdAdj : Adjunction (diagFunctor PtdSetCat) ptdProdFunctor where
  homEquiv := fun _ _ =>
    { toFun := fun fg =>
        ⟨fun a => (fg.1.val a, fg.2.val a), Prod.ext fg.1.property fg.2.property⟩
      invFun := fun h =>
        (⟨fun a => (h.val a).1, congrArg Prod.fst h.property⟩,
         ⟨fun a => (h.val a).2, congrArg Prod.snd h.property⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  nat_left := fun _ _ => rfl
  nat_right := fun _ _ => rfl

private def diagSupLatAdj : Adjunction (diagFunctor SupLatCat) supLatProdFunctor where
  homEquiv := fun L MN =>
    { toFun := fun fg =>
        ⟨fun l => (fg.1.val l, fg.2.val l), fun P => by
          apply Prod.ext
          · exact (fg.1.property P).trans <|
              MN.1.le_antisymm
                (MN.1.sup_le _ _ fun x ⟨l, hl, hx⟩ =>
                  MN.1.le_sup _ x ⟨fg.2.val l, ⟨l, hl, Prod.ext hx rfl⟩⟩)
                (MN.1.sup_le _ _ fun x ⟨_, ⟨l, hl, hEq⟩⟩ =>
                  MN.1.le_sup _ x ⟨l, hl, congrArg Prod.fst hEq⟩)
          · exact (fg.2.property P).trans <|
              MN.2.le_antisymm
                (MN.2.sup_le _ _ fun y ⟨l, hl, hy⟩ =>
                  MN.2.le_sup _ y ⟨fg.1.val l, ⟨l, hl, Prod.ext rfl hy⟩⟩)
                (MN.2.sup_le _ _ fun y ⟨_, ⟨l, hl, hEq⟩⟩ =>
                  MN.2.le_sup _ y ⟨l, hl, congrArg Prod.snd hEq⟩)⟩
      invFun := fun h =>
        (⟨fun l => (h.val l).1, fun P =>
            (congrArg Prod.fst (h.property P)).trans <|
              MN.1.le_antisymm
                (MN.1.sup_le _ _ fun x ⟨_, ⟨l, hl, hEq⟩⟩ =>
                  MN.1.le_sup _ x ⟨l, hl, congrArg Prod.fst hEq⟩)
                (MN.1.sup_le _ _ fun x ⟨l, hl, hx⟩ =>
                  MN.1.le_sup _ x ⟨(h.val l).2, ⟨l, hl, Prod.ext hx rfl⟩⟩)⟩,
         ⟨fun l => (h.val l).2, fun P =>
            (congrArg Prod.snd (h.property P)).trans <|
              MN.2.le_antisymm
                (MN.2.sup_le _ _ fun y ⟨_, ⟨l, hl, hEq⟩⟩ =>
                  MN.2.le_sup _ y ⟨l, hl, congrArg Prod.snd hEq⟩)
                (MN.2.sup_le _ _ fun y ⟨l, hl, hy⟩ =>
                  MN.2.le_sup _ y ⟨(h.val l).1, ⟨l, hl, Prod.ext rfl hy⟩⟩)⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  nat_left := fun _ _ => rfl
  nat_right := fun _ _ => rfl

private def foldSquare :
    DirectImageSuspensionSquare PtdSetCat (ProdCat PtdSetCat) SupLatCat (ProdCat SupLatCat) where
  fPullH := diagFunctor PtdSetCat
  fPushH := ptdProdFunctor
  adjH := diagPtdAdj
  fPullS := diagFunctor SupLatCat
  fPushS := supLatProdFunctor
  adjS := diagSupLatAdj
  suspX := powPtdFunctor
  loopX := forgetSupLat
  adjX := powAdj
  suspY := prodFunctor powPtdFunctor
  loopY := prodFunctor forgetSupLat
  adjY := prodAdj powAdj
  pullComm :=
    { hom := fun A => (ProdCat SupLatCat).id (powPtdObj A, powPtdObj A)
      inv := fun A => (ProdCat SupLatCat).id (powPtdObj A, powPtdObj A)
      hom_inv := fun _ => (ProdCat SupLatCat).id_comp _
      inv_hom := fun _ => (ProdCat SupLatCat).id_comp _
      naturality := fun _ => rfl }

theorem OMA.solution : type_of% @OMA.S_mo_354628.main := by
  refine ⟨?p1, ?p2, ?p3⟩
  · -- (1) Naturality of the canonical Beck–Chevalley mate
    intro HX HY SX SY sq E E' g
    dsimp only [directImageMate]
    rw [← sq.adjS.nat_left, ← sq.adjS.nat_right]
    congr 1
    have h1 := (SY.comp_assoc
      (sq.fPullS.map (sq.suspX.map (sq.fPushH.map g)))
      (sq.pullComm.inv (sq.fPushH.obj E'))
      (sq.suspY.map (sq.adjH.counit E'))).symm
    have h2 : SY.comp (SY.comp (sq.fPullS.map (sq.suspX.map (sq.fPushH.map g)))
                (sq.pullComm.inv (sq.fPushH.obj E'))) (sq.suspY.map (sq.adjH.counit E')) =
              SY.comp (SY.comp (sq.pullComm.inv (sq.fPushH.obj E))
                (sq.suspY.map (sq.fPullH.map (sq.fPushH.map g)))) (sq.suspY.map (sq.adjH.counit E')) :=
      congrArg (fun k => SY.comp k (sq.suspY.map (sq.adjH.counit E')))
        (natIso_inv_naturality sq.pullComm (sq.fPushH.map g))
    have h3 := SY.comp_assoc
      (sq.pullComm.inv (sq.fPushH.obj E))
      (sq.suspY.map (sq.fPullH.map (sq.fPushH.map g)))
      (sq.suspY.map (sq.adjH.counit E'))
    have h4 : SY.comp (sq.pullComm.inv (sq.fPushH.obj E))
                (SY.comp (sq.suspY.map (sq.fPullH.map (sq.fPushH.map g)))
                  (sq.suspY.map (sq.adjH.counit E'))) =
              SY.comp (sq.pullComm.inv (sq.fPushH.obj E))
                (sq.suspY.map (HY.comp (sq.adjH.counit E) g)) :=
      congrArg (SY.comp (sq.pullComm.inv (sq.fPushH.obj E)))
        ((sq.suspY.map_comp _ _).symm.trans (congrArg sq.suspY.map (counit_naturality sq.adjH g)))
    have h5 : SY.comp (sq.pullComm.inv (sq.fPushH.obj E))
                (sq.suspY.map (HY.comp (sq.adjH.counit E) g)) =
              SY.comp (SY.comp (sq.pullComm.inv (sq.fPushH.obj E))
                (sq.suspY.map (sq.adjH.counit E))) (sq.suspY.map g) :=
      (congrArg (SY.comp (sq.pullComm.inv (sq.fPushH.obj E))) (sq.suspY.map_comp _ _)).trans
        (SY.comp_assoc _ _ _).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  · -- (2) Positive criterion: adjoint equivalences force β_E to be an isomorphism
    intro HX HY SX SY sq hEqH hEqS E
    dsimp only [directImageMate]
    refine isIso_homEquiv_of_isAdjointEquiv sq.adjS hEqS ?_
    refine isIso_comp ?_ (isIso_map sq.suspY (hEqH.2 E))
    exact ⟨sq.pullComm.hom (sq.fPushH.obj E),
      sq.pullComm.inv_hom (sq.fPushH.obj E),
      sq.pullComm.hom_inv (sq.fPushH.obj E)⟩
  · -- (3) Smooth finite étale fold model with positive and negative witnesses
    refine ⟨foldSquare, rfl, rfl, rfl, rfl, ?pos, ?neg⟩
    · -- (3a) Positive witness: β_{(A, 1)} is an isomorphism
      intro A
      let inv : SupLatCat.Hom (supLatProdFunctor.obj (powPtdObj A, powPtdObj PtdUnit))
          (powPtdObj (ptdProdFunctor.obj (A, PtdUnit))) :=
        ⟨fun ST => ⟨fun p => ST.1.val p.1, ST.1.property⟩, fun P => by
          apply (powPtdObj (ptdProdFunctor.obj (A, PtdUnit))).le_antisymm
          · intro p hp
            dsimp only [supLatProdFunctor, powPtdObj] at hp
            rcases hp with hpt | ⟨S, ⟨T, hP⟩, hSp⟩
            · exact Or.inl (Prod.ext hpt rfl)
            · exact Or.inr ⟨⟨fun q => S.val q.1, S.property⟩, ⟨(S, T), hP, rfl⟩, hSp⟩
          · intro p hp
            rcases hp with hpt | ⟨_, ⟨⟨S, T⟩, hP, rfl⟩, hSp⟩
            · exact Or.inl (congrArg Prod.fst hpt)
            · exact Or.inr ⟨S, ⟨T, hP⟩, hSp⟩⟩
      refine ⟨inv, ?_, ?_⟩
      · apply Subtype.ext
        funext S
        apply (powPtdObj (ptdProdFunctor.obj (A, PtdUnit))).le_antisymm
        · intro p hp
          rcases p with ⟨a, ⟨⟩⟩
          dsimp only [SupLatCat, inv, directImageMate, foldSquare, diagSupLatAdj, diagPtdAdj,
            powPtdFunctor, prodFunctor, ProdCat, Equiv.coe_fn_mk, Adjunction.counit] at hp ⊢
          rcases hp with rfl | ⟨⟨a', ⟨⟩⟩, hS, rfl⟩
          · exact S.property
          · exact hS
        · intro p hp
          rcases p with ⟨a, ⟨⟩⟩
          exact Or.inr ⟨(a, ()), hp, rfl⟩
      · apply Subtype.ext
        funext ST
        rcases ST with ⟨S, T⟩
        apply Prod.ext
        · apply (powPtdObj A).le_antisymm
          · intro a ha
            rcases ha with rfl | ⟨⟨a', ⟨⟩⟩, hS, rfl⟩
            · exact S.property
            · exact hS
          · intro a ha
            exact Or.inr ⟨(a, ()), ha, rfl⟩
        · apply (powPtdObj PtdUnit).le_antisymm
          · intro u _
            rcases u with ⟨⟩
            exact T.property
          · intro u _
            rcases u with ⟨⟩
            exact Or.inl rfl
    · -- (3b) Negative witness: β_{(S^0, S^0)} is NOT an isomorphism
      rintro ⟨inv, hleft, _⟩
      let S1 : (powPtdObj (ptdProdFunctor.obj (PtdS0, PtdS0))).ty :=
        ⟨fun p => p = (false, false) ∨ p = (true, false) ∨ p = (false, true), Or.inl rfl⟩
      let S2 : (powPtdObj (ptdProdFunctor.obj (PtdS0, PtdS0))).ty :=
        ⟨fun p => p = (false, false) ∨ p = (true, true), Or.inl rfl⟩
      have hmate : (directImageMate foldSquare (PtdS0, PtdS0)).val S1 =
          (directImageMate foldSquare (PtdS0, PtdS0)).val S2 := by
        apply Prod.ext
        · apply (powPtdObj PtdS0).le_antisymm
          · intro a _
            cases a
            · exact Or.inl rfl
            · exact Or.inr ⟨(true, true), Or.inr rfl, rfl⟩
          · intro a _
            cases a
            · exact Or.inl rfl
            · exact Or.inr ⟨(true, false), Or.inr (Or.inl rfl), rfl⟩
        · apply (powPtdObj PtdS0).le_antisymm
          · intro b _
            cases b
            · exact Or.inl rfl
            · exact Or.inr ⟨(true, true), Or.inr rfl, rfl⟩
          · intro b _
            cases b
            · exact Or.inl rfl
            · exact Or.inr ⟨(false, true), Or.inr (Or.inr rfl), rfl⟩
      have hS12 : S1 = S2 := by
        have h1 := congrArg (fun f : SupLatHom _ _ => f.val S1) hleft
        have h2 := congrArg (fun f : SupLatHom _ _ => f.val S2) hleft
        exact h1.symm.trans ((congrArg inv.val hmate).trans h2)
      have hmem : S1.val (true, true) := hS12 ▸ Or.inr rfl
      rcases hmem with h | h | h <;> cases h
