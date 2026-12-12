import OMAStatements.S_mo_500353

/-!
# Proof of MO-500353: Ind-completion functor as a left adjoint

Complete proof of `OMA.S_mo_500353.main` via flat presheaves (`IndObj C`).
-/

namespace OMA.P_mo_500353

open OMA.S_mo_500353

private structure PSh (C : SmallCat) where
  obj : C.Obj → Type 0
  map : ∀ {x y : C.Obj}, C.Hom x y → obj y → obj x
  map_id : ∀ (x : C.Obj) (a : obj x), map (C.id x) a = a
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y) (a : obj z),
    map (C.comp g f) a = map f (map g a)

private structure PShHom {C : SmallCat} (F G : PSh C) where
  app : ∀ x : C.Obj, F.obj x → G.obj x
  naturality : ∀ {x y : C.Obj} (f : C.Hom x y) (a : F.obj y),
    app x (F.map f a) = G.map f (app y a)

private theorem pshHom_ext {C : SmallCat} {F G : PSh C} {η θ : PShHom F G}
    (h : ∀ x a, η.app x a = θ.app x a) : η = θ := by
  cases η; cases θ; congr; funext x a; exact h x a

private def elementsCat {C : SmallCat} (F : PSh C) : SmallCat where
  Obj := Σ x : C.Obj, F.obj x
  Hom p q := { f : C.Hom p.1 q.1 // F.map f q.2 = p.2 }
  id p := ⟨C.id p.1, F.map_id p.1 p.2⟩
  comp g f := ⟨C.comp g.1 f.1, by rw [F.map_comp, g.2, f.2]⟩
  id_comp f := Subtype.ext (C.id_comp f.1)
  comp_id f := Subtype.ext (C.comp_id f.1)
  assoc h g f := Subtype.ext (C.assoc h.1 g.1 f.1)

private structure IndObj (C : SmallCat) where
  psh : PSh C
  flat : IsFiltered (elementsCat psh)

private def indRawCat (C : SmallCat) : Cat where
  Obj := IndObj C
  Hom F G := PShHom F.psh G.psh
  id F :=
    { app := fun _ a => a
      naturality := fun _ _ => rfl }
  comp η θ :=
    { app := fun x a => η.app x (θ.app x a)
      naturality := fun f a => by rw [θ.naturality, η.naturality] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private def ColimRel {C : SmallCat} {I : FilteredCat}
    (G : Diagram I.cat (indRawCat C)) (x : C.Obj)
    (p q : Σ i : I.cat.Obj, (G.obj i).psh.obj x) : Prop :=
  ∃ (k : I.cat.Obj) (u : I.cat.Hom p.1 k) (v : I.cat.Hom q.1 k),
    (G.map u).app x p.2 = (G.map v).app x q.2

private theorem colimRel_refl {C : SmallCat} {I : FilteredCat}
    (G : Diagram I.cat (indRawCat C)) (x : C.Obj)
    (p : Σ i : I.cat.Obj, (G.obj i).psh.obj x) : ColimRel G x p p :=
  ⟨p.1, I.cat.id p.1, I.cat.id p.1, rfl⟩

private theorem colimRel_symm {C : SmallCat} {I : FilteredCat}
    (G : Diagram I.cat (indRawCat C)) (x : C.Obj)
    {p q : Σ i : I.cat.Obj, (G.obj i).psh.obj x}
    (h : ColimRel G x p q) : ColimRel G x q p := by
  rcases h with ⟨k, u, v, h⟩
  exact ⟨k, v, u, h.symm⟩

private theorem colimRel_trans {C : SmallCat} {I : FilteredCat}
    (G : Diagram I.cat (indRawCat C)) (x : C.Obj)
    {p q r : Σ i : I.cat.Obj, (G.obj i).psh.obj x}
    (h1 : ColimRel G x p q) (h2 : ColimRel G x q r) : ColimRel G x p r := by
  rcases h1 with ⟨k1, u1, v1, h1⟩
  rcases h2 with ⟨k2, u2, v2, h2⟩
  rcases I.filtered.2.1 k1 k2 with ⟨k, ⟨α1⟩, ⟨α2⟩⟩
  rcases I.filtered.2.2 (I.cat.comp α1 v1) (I.cat.comp α2 u2) with ⟨k', w, hw⟩
  refine ⟨k', I.cat.comp w (I.cat.comp α1 u1), I.cat.comp w (I.cat.comp α2 v2), ?_⟩
  have e1 : (G.map (I.cat.comp w (I.cat.comp α1 u1))).app x p.2 =
      (G.map w).app x ((G.map α1).app x ((G.map u1).app x p.2)) := by
    rw [G.map_comp, G.map_comp]; rfl
  have e2 : (G.map (I.cat.comp w (I.cat.comp α2 v2))).app x r.2 =
      (G.map w).app x ((G.map α2).app x ((G.map v2).app x r.2)) := by
    rw [G.map_comp, G.map_comp]; rfl
  have em1 : (G.map (I.cat.comp w (I.cat.comp α1 v1))).app x q.2 =
      (G.map w).app x ((G.map α1).app x ((G.map v1).app x q.2)) := by
    rw [G.map_comp, G.map_comp]; rfl
  have em2 : (G.map (I.cat.comp w (I.cat.comp α2 u2))).app x q.2 =
      (G.map w).app x ((G.map α2).app x ((G.map u2).app x q.2)) := by
    rw [G.map_comp, G.map_comp]; rfl
  rw [e1, h1, ← em1, hw, em2, h2, ← e2]

private theorem colimRel_of_quot_eq {C : SmallCat} {I : FilteredCat}
    (G : Diagram I.cat (indRawCat C)) (x : C.Obj)
    {p q : Σ i : I.cat.Obj, (G.obj i).psh.obj x}
    (h : Quot.mk (ColimRel G x) p = Quot.mk (ColimRel G x) q) : ColimRel G x p q := by
  let P : Quot (ColimRel G x) → Prop := Quot.lift (fun r => ColimRel G x p r)
    (fun a b hab => propext
      ⟨fun hpa => colimRel_trans G x hpa hab,
       fun hpb => colimRel_trans G x hpb (colimRel_symm G x hab)⟩)
  have hp : P (Quot.mk (ColimRel G x) p) := colimRel_refl G x p
  rw [h] at hp
  exact hp

private def indColimPSh {C : SmallCat} (I : FilteredCat) (G : Diagram I.cat (indRawCat C)) :
    PSh C where
  obj x := Quot (ColimRel G x)
  map {x y} f := Quot.lift
    (fun p => Quot.mk (ColimRel G x) ⟨p.1, (G.obj p.1).psh.map f p.2⟩)
    (fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩ => Quot.sound ⟨k, u, v, by
      have hi := (G.map u).naturality f a
      have hj := (G.map v).naturality f b
      dsimp only [indRawCat] at hi hj
      rw [hi, hj, h]⟩)
  map_id x := by
    intro q
    induction q using Quot.ind with
    | _ p =>
      dsimp only
      rw [(G.obj p.1).psh.map_id]
  map_comp g f := by
    intro q
    induction q using Quot.ind with
    | _ p =>
      dsimp only
      rw [(G.obj p.1).psh.map_comp]

private theorem indColim_flat {C : SmallCat} (I : FilteredCat)
    (G : Diagram I.cat (indRawCat C)) :
    IsFiltered (elementsCat (indColimPSh I G)) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases I.filtered.1 with ⟨i0⟩
    rcases (G.obj i0).flat.1 with ⟨⟨x0, a0⟩⟩
    exact ⟨⟨x0, Quot.mk _ ⟨i0, a0⟩⟩⟩
  · rintro ⟨x1, q1⟩ ⟨x2, q2⟩
    induction q1 using Quot.ind with
    | _ p1 =>
      induction q2 using Quot.ind with
      | _ p2 =>
        rcases I.filtered.2.1 p1.1 p2.1 with ⟨k, ⟨fk1⟩, ⟨fk2⟩⟩
        let a1k := (G.map fk1).app x1 p1.2
        let a2k := (G.map fk2).app x2 p2.2
        rcases (G.obj k).flat.2.1 ⟨x1, a1k⟩ ⟨x2, a2k⟩ with ⟨⟨z, az⟩, ⟨⟨f1, hf1⟩⟩, ⟨⟨f2, hf2⟩⟩⟩
        refine ⟨⟨z, Quot.mk _ ⟨k, az⟩⟩, ⟨⟨f1, ?_⟩⟩, ⟨⟨f2, ?_⟩⟩⟩
        · dsimp only [indColimPSh]
          rw [hf1]
          exact Quot.sound ⟨k, I.cat.id k, fk1, by rw [G.map_id]; rfl⟩
        · dsimp only [indColimPSh]
          rw [hf2]
          exact Quot.sound ⟨k, I.cat.id k, fk2, by rw [G.map_id]; rfl⟩
  · rintro ⟨x1, q1⟩ ⟨x2, q2⟩ ⟨u, hu⟩ ⟨v, hv⟩
    induction q2 using Quot.ind with
    | _ p2 =>
      have hq : Quot.mk (ColimRel G x1) ⟨p2.1, (G.obj p2.1).psh.map u p2.2⟩ =
          Quot.mk (ColimRel G x1) ⟨p2.1, (G.obj p2.1).psh.map v p2.2⟩ :=
        hu.trans hv.symm
      rcases colimRel_of_quot_eq G x1 hq with ⟨k, f1, f2, hf⟩
      rcases I.filtered.2.2 f1 f2 with ⟨k', w, hw⟩
      let h : I.cat.Hom p2.1 k' := I.cat.comp w f1
      have hmap : (G.map h).app x1 ((G.obj p2.1).psh.map u p2.2) =
          (G.map h).app x1 ((G.obj p2.1).psh.map v p2.2) := by
        have h1 : (G.map h).app x1 ((G.obj p2.1).psh.map u p2.2) =
            (G.map w).app x1 ((G.map f1).app x1 ((G.obj p2.1).psh.map u p2.2)) := by
          dsimp only [h]; rw [G.map_comp]; rfl
        have h2 : (G.map (I.cat.comp w f2)).app x1 ((G.obj p2.1).psh.map v p2.2) =
            (G.map w).app x1 ((G.map f2).app x1 ((G.obj p2.1).psh.map v p2.2)) := by
          rw [G.map_comp]; rfl
        have h12 : h = I.cat.comp w f2 := hw
        rw [h1, hf, ← h2, ← h12]
      have hnat1 := (G.map h).naturality u p2.2
      have hnat2 := (G.map h).naturality v p2.2
      have huv : (G.obj k').psh.map v ((G.map h).app x2 p2.2) =
          (G.obj k').psh.map u ((G.map h).app x2 p2.2) := by
        rw [← hnat1, ← hnat2, hmap]
      rcases (G.obj k').flat.2.2 (i := ⟨x1, (G.obj k').psh.map u ((G.map h).app x2 p2.2)⟩)
        (j := ⟨x2, (G.map h).app x2 p2.2⟩) ⟨u, rfl⟩ ⟨v, huv⟩ with ⟨⟨x3, a3⟩, ⟨t, ht⟩, heq⟩
      refine ⟨⟨x3, Quot.mk _ ⟨k', a3⟩⟩, ⟨t, ?_⟩, Subtype.ext (by exact (congrArg Subtype.val heq : C.comp t u = C.comp t v))⟩
      dsimp only [indColimPSh]
      rw [ht]
      exact Quot.sound ⟨k', I.cat.id k', h, by rw [G.map_id]; rfl⟩

private def indCat (C : SmallCat) : FilteredCocompleteCat where
  cat := indRawCat C
  colim I G :=
    { apex :=
        { psh := indColimPSh I G
          flat := indColim_flat I G }
      cocone :=
        { leg := fun i =>
            { app := fun x a => Quot.mk (ColimRel G x) ⟨i, a⟩
              naturality := fun _ _ => rfl }
          compat := fun {i j} f => by
            apply pshHom_ext
            intro x a
            exact Quot.sound ⟨j, I.cat.id j, f, by rw [G.map_id]; rfl⟩ }
      univ := fun Y =>
        { toFun := fun c =>
            { app := fun x => Quot.lift (fun p => (c.leg p.1).app x p.2)
                (fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩ => by
                  have hi := congrFun (congrArg PShHom.app (c.compat u)) x
                  have hj := congrFun (congrArg PShHom.app (c.compat v)) x
                  have hia := congrFun hi a
                  have hjb := congrFun hj b
                  dsimp only [indRawCat] at hia hjb
                  rw [← hia, ← hjb, h])
              naturality := fun f q => by
                induction q using Quot.ind with
                | _ p => exact (c.leg p.1).naturality f p.2 }
          invFun := fun g =>
            { leg := fun i =>
                { app := fun x a => g.app x (Quot.mk _ ⟨i, a⟩)
                  naturality := fun f a => g.naturality f (Quot.mk _ ⟨i, a⟩) }
              compat := fun {i j} f => by
                apply pshHom_ext
                intro x a
                exact congrArg (g.app x)
                  (Quot.sound ⟨j, I.cat.id j, f, by rw [G.map_id]; rfl⟩) }
          left_inv := fun c => by
            cases c
            rfl
          right_inv := fun g => by
            apply pshHom_ext
            intro x q
            induction q using Quot.ind with
            | _ p => rfl }
      univ_leg := fun _ _ _ => rfl }

private def yonedaInd (C : SmallCat) : Functor (liftSmallCat C) (indCat C).cat where
  obj x :=
    { psh :=
        { obj := fun y => C.Hom y x.down
          map := fun f g => C.comp g f
          map_id := fun _ f => C.comp_id f
          map_comp := fun g f h => C.assoc h g f }
      flat :=
        ⟨⟨⟨x.down, C.id x.down⟩⟩,
         fun ⟨_, f1⟩ ⟨_, f2⟩ =>
           ⟨⟨x.down, C.id x.down⟩, ⟨⟨f1, C.id_comp f1⟩⟩, ⟨⟨f2, C.id_comp f2⟩⟩⟩,
         fun {p1 p2} u v => by
           refine ⟨⟨x.down, C.id x.down⟩, ⟨p2.2, C.id_comp p2.2⟩, Subtype.ext ?_⟩
           exact u.2.trans v.2.symm⟩ }
  map f :=
    { app := fun _ g => C.comp f g
      naturality := fun g h => C.assoc f h g }
  map_id x := by
    apply pshHom_ext
    intro y g
    exact C.id_comp g
  map_comp g f := by
    apply pshHom_ext
    intro y h
    exact (C.assoc g f h).symm

private def repHom {C : SmallCat} {F : IndObj C} {c : C.Obj} (a : F.psh.obj c) :
    PShHom ((yonedaInd C).obj ⟨c⟩).psh F.psh where
  app _ f := F.psh.map f a
  naturality g f := F.psh.map_comp f g a

private def eltDiag {C : SmallCat} {D : FilteredCocompleteCat}
    (Φ : Functor (liftSmallCat C) D.cat) (F : IndObj C) :
    Diagram (elementsCat F.psh) D.cat where
  obj p := Φ.obj ⟨p.1⟩
  map f := Φ.map f.1
  map_id p := Φ.map_id ⟨p.1⟩
  map_comp {p q r} g f := Φ.map_comp (x := ⟨p.1⟩) (y := ⟨q.1⟩) (z := ⟨r.1⟩) g.1 f.1

private theorem colim_hom_uniq {I : SmallCat} {D : Cat} {F : Diagram I D}
    (col : ColimitCocone F) {y : D.Obj} (m1 m2 : D.Hom col.apex y)
    (hm : ∀ i : I.Obj, D.comp m1 (col.cocone.leg i) = D.comp m2 (col.cocone.leg i)) : m1 = m2 := by
  have hc : (col.univ y).symm m1 = (col.univ y).symm m2 := by
    have e1 : ∀ i, D.comp m1 (col.cocone.leg i) = ((col.univ y).symm m1).leg i := by
      intro i
      have h := col.univ_leg y ((col.univ y).symm m1) i
      have hr1 : (col.univ y) ((col.univ y).symm m1) = m1 := (col.univ y).right_inv m1
      rw [hr1] at h
      exact h
    have e2 : ∀ i, D.comp m2 (col.cocone.leg i) = ((col.univ y).symm m2).leg i := by
      intro i
      have h := col.univ_leg y ((col.univ y).symm m2) i
      have hr2 : (col.univ y) ((col.univ y).symm m2) = m2 := (col.univ y).right_inv m2
      rw [hr2] at h
      exact h
    cases h1 : (col.univ y).symm m1 with
    | mk l1 c1 =>
      cases h2 : (col.univ y).symm m2 with
      | mk l2 c2 =>
        congr
        funext i
        have a1 := e1 i
        have a2 := e2 i
        rw [h1] at a1
        rw [h2] at a2
        exact a1.symm.trans ((hm i).trans a2)
  exact ((col.univ y).right_inv m1).symm.trans
    ((congrArg (col.univ y) hc).trans ((col.univ y).right_inv m2))

private def eltCoconeMapCocone {C : SmallCat} {D : FilteredCocompleteCat}
    (Φ : Functor (liftSmallCat C) D.cat) {F G : IndObj C} (η : PShHom F.psh G.psh) :
    Cocone (eltDiag Φ F) (D.colim ⟨elementsCat G.psh, G.flat⟩ (eltDiag Φ G)).apex where
  leg p := (D.colim ⟨elementsCat G.psh, G.flat⟩ (eltDiag Φ G)).cocone.leg ⟨p.1, η.app p.1 p.2⟩
  compat {p q} f :=
    (D.colim ⟨elementsCat G.psh, G.flat⟩ (eltDiag Φ G)).cocone.compat
      (i := ⟨p.1, η.app p.1 p.2⟩) (j := ⟨q.1, η.app q.1 q.2⟩)
      ⟨f.1, by rw [← η.naturality f.1 q.2, f.2]⟩

private def eltCoconeMap {C : SmallCat} {D : FilteredCocompleteCat}
    (Φ : Functor (liftSmallCat C) D.cat) {F G : IndObj C} (η : PShHom F.psh G.psh) :
    D.cat.Hom
      (D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)).apex
      (D.colim ⟨elementsCat G.psh, G.flat⟩ (eltDiag Φ G)).apex :=
  (D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)).univ _ (eltCoconeMapCocone Φ η)

private def lanFun {C : SmallCat} {D : FilteredCocompleteCat}
    (Φ : Functor (liftSmallCat C) D.cat) : Functor (indCat C).cat D.cat where
  obj F := (D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)).apex
  map η := eltCoconeMap Φ η
  map_id F := by
    refine colim_hom_uniq (D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)) _ _ (fun p => ?_)
    dsimp only [indCat, indRawCat, eltCoconeMap]
    rw [ColimitCocone.univ_leg, D.cat.id_comp]
    rfl
  map_comp {F G H} θ η := by
    let colF := D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)
    let colG := D.colim ⟨elementsCat G.psh, G.flat⟩ (eltDiag Φ G)
    refine colim_hom_uniq colF _ _ (fun p => ?_)
    refine (colF.univ_leg _ (eltCoconeMapCocone Φ ((indCat C).cat.comp θ η)) p).trans ?_
    refine Eq.trans ?_ (D.cat.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (D.cat.comp (eltCoconeMap Φ θ))
      (colF.univ_leg _ (eltCoconeMapCocone Φ η) p).symm)
    exact (colG.univ_leg _ (eltCoconeMapCocone Φ θ) ⟨p.1, η.app p.1 p.2⟩).symm

private def lanPreserves {C : SmallCat} {D : FilteredCocompleteCat}
    (Φ : Functor (liftSmallCat C) D.cat) : PreservesFilteredColimit (lanFun Φ) where
  inv I G := by
    let colInd := (indCat C).colim I G
    let colIndElt := D.colim ⟨elementsCat colInd.apex.psh, colInd.apex.flat⟩
      (eltDiag Φ colInd.apex)
    let colD := D.colim I (Diagram.mapFunctor (lanFun Φ) G)
    refine colIndElt.univ colD.apex
      { leg := fun p => Quot.lift
          (fun (q : Σ i : I.cat.Obj, (G.obj i).psh.obj p.1) =>
            D.cat.comp (colD.cocone.leg q.1)
              ((D.colim ⟨elementsCat (G.obj q.1).psh, (G.obj q.1).flat⟩
                (eltDiag Φ (G.obj q.1))).cocone.leg ⟨p.1, q.2⟩))
          (fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, hu⟩ => by
            dsimp only
            have hiu : D.cat.comp (colD.cocone.leg k) (eltCoconeMap Φ (G.map u)) = colD.cocone.leg i :=
              colD.cocone.compat u
            have hjv : D.cat.comp (colD.cocone.leg k) (eltCoconeMap Φ (G.map v)) = colD.cocone.leg j :=
              colD.cocone.compat v
            have lu : D.cat.comp (eltCoconeMap Φ (G.map u))
                ((D.colim ⟨elementsCat (G.obj i).psh, (G.obj i).flat⟩
                  (eltDiag Φ (G.obj i))).cocone.leg ⟨p.1, a⟩) =
                (D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                  (eltDiag Φ (G.obj k))).cocone.leg ⟨p.1, (G.map u).app p.1 a⟩ :=
              (D.colim ⟨elementsCat (G.obj i).psh, (G.obj i).flat⟩
                (eltDiag Φ (G.obj i))).univ_leg _ (eltCoconeMapCocone Φ (G.map u)) ⟨p.1, a⟩
            have lv : D.cat.comp (eltCoconeMap Φ (G.map v))
                ((D.colim ⟨elementsCat (G.obj j).psh, (G.obj j).flat⟩
                  (eltDiag Φ (G.obj j))).cocone.leg ⟨p.1, b⟩) =
                (D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                  (eltDiag Φ (G.obj k))).cocone.leg ⟨p.1, (G.map v).app p.1 b⟩ :=
              (D.colim ⟨elementsCat (G.obj j).psh, (G.obj j).flat⟩
                (eltDiag Φ (G.obj j))).univ_leg _ (eltCoconeMapCocone Φ (G.map v)) ⟨p.1, b⟩
            have lhs_eq : D.cat.comp (colD.cocone.leg i)
                ((D.colim ⟨elementsCat (G.obj i).psh, (G.obj i).flat⟩
                  (eltDiag Φ (G.obj i))).cocone.leg ⟨p.1, a⟩) =
                D.cat.comp (colD.cocone.leg k)
                ((D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                  (eltDiag Φ (G.obj k))).cocone.leg ⟨p.1, (G.map u).app p.1 a⟩) :=
              (congrArg (fun m => D.cat.comp m _) hiu.symm).trans
                ((D.cat.assoc _ _ _).symm.trans (congrArg (D.cat.comp (colD.cocone.leg k)) lu))
            have rhs_eq : D.cat.comp (colD.cocone.leg j)
                ((D.colim ⟨elementsCat (G.obj j).psh, (G.obj j).flat⟩
                  (eltDiag Φ (G.obj j))).cocone.leg ⟨p.1, b⟩) =
                D.cat.comp (colD.cocone.leg k)
                ((D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                  (eltDiag Φ (G.obj k))).cocone.leg ⟨p.1, (G.map v).app p.1 b⟩) :=
              (congrArg (fun m => D.cat.comp m _) hjv.symm).trans
                ((D.cat.assoc _ _ _).symm.trans (congrArg (D.cat.comp (colD.cocone.leg k)) lv))
            have hmid : D.cat.comp (colD.cocone.leg k)
                ((D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                  (eltDiag Φ (G.obj k))).cocone.leg ⟨p.1, (G.map u).app p.1 a⟩) =
                D.cat.comp (colD.cocone.leg k)
                ((D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                  (eltDiag Φ (G.obj k))).cocone.leg ⟨p.1, (G.map v).app p.1 b⟩) := by
              have hu' : (G.map u).app p.1 a = (G.map v).app p.1 b := hu
              rw [hu']
            exact lhs_eq.trans (hmid.trans rhs_eq.symm))
          p.2
        compat := fun {p1 p2} f => by
          rcases p1 with ⟨x1, q1⟩
          rcases p2 with ⟨x2, q2⟩
          induction q2 using Quot.ind with
          | _ r2 =>
            let f0 : C.Hom x1 x2 := f.1
            have hc : D.cat.comp ((D.colim ⟨elementsCat (G.obj r2.1).psh, (G.obj r2.1).flat⟩
                (eltDiag Φ (G.obj r2.1))).cocone.leg ⟨x2, r2.2⟩)
                ((eltDiag Φ ((indCat C).colim I G).apex).map f) =
                (D.colim ⟨elementsCat (G.obj r2.1).psh, (G.obj r2.1).flat⟩
                (eltDiag Φ (G.obj r2.1))).cocone.leg ⟨x1, (G.obj r2.1).psh.map f0 r2.2⟩ :=
              (D.colim ⟨elementsCat (G.obj r2.1).psh, (G.obj r2.1).flat⟩
                (eltDiag Φ (G.obj r2.1))).cocone.compat
                (i := ⟨x1, (G.obj r2.1).psh.map f0 r2.2⟩) (j := ⟨x2, r2.2⟩) ⟨f0, rfl⟩
            have hf2 : Quot.mk (ColimRel G x1) ⟨r2.1, (G.obj r2.1).psh.map f0 r2.2⟩ = q1 := f.2
            have hrhs : D.cat.comp (colD.cocone.leg r2.1)
                ((D.colim ⟨elementsCat (G.obj r2.1).psh, (G.obj r2.1).flat⟩
                  (eltDiag Φ (G.obj r2.1))).cocone.leg ⟨x1, (G.obj r2.1).psh.map f0 r2.2⟩) =
                Quot.lift
                  (fun (q : Σ i : I.cat.Obj, (G.obj i).psh.obj x1) =>
                    D.cat.comp (colD.cocone.leg q.1)
                      ((D.colim ⟨elementsCat (G.obj q.1).psh, (G.obj q.1).flat⟩
                        (eltDiag Φ (G.obj q.1))).cocone.leg ⟨x1, q.2⟩))
                  (fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, hu⟩ => by
                    dsimp only
                    have hiu : D.cat.comp (colD.cocone.leg k) (eltCoconeMap Φ (G.map u)) = colD.cocone.leg i :=
                      colD.cocone.compat u
                    have hjv : D.cat.comp (colD.cocone.leg k) (eltCoconeMap Φ (G.map v)) = colD.cocone.leg j :=
                      colD.cocone.compat v
                    have lu : D.cat.comp (eltCoconeMap Φ (G.map u))
                        ((D.colim ⟨elementsCat (G.obj i).psh, (G.obj i).flat⟩
                          (eltDiag Φ (G.obj i))).cocone.leg ⟨x1, a⟩) =
                        (D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                          (eltDiag Φ (G.obj k))).cocone.leg ⟨x1, (G.map u).app x1 a⟩ :=
                      (D.colim ⟨elementsCat (G.obj i).psh, (G.obj i).flat⟩
                        (eltDiag Φ (G.obj i))).univ_leg _ (eltCoconeMapCocone Φ (G.map u)) ⟨x1, a⟩
                    have lv : D.cat.comp (eltCoconeMap Φ (G.map v))
                        ((D.colim ⟨elementsCat (G.obj j).psh, (G.obj j).flat⟩
                          (eltDiag Φ (G.obj j))).cocone.leg ⟨x1, b⟩) =
                        (D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                          (eltDiag Φ (G.obj k))).cocone.leg ⟨x1, (G.map v).app x1 b⟩ :=
                      (D.colim ⟨elementsCat (G.obj j).psh, (G.obj j).flat⟩
                        (eltDiag Φ (G.obj j))).univ_leg _ (eltCoconeMapCocone Φ (G.map v)) ⟨x1, b⟩
                    have lhs_eq := (congrArg (fun m => D.cat.comp m _) hiu.symm).trans
                      ((D.cat.assoc _ _ _).symm.trans (congrArg (D.cat.comp (colD.cocone.leg k)) lu))
                    have rhs_eq := (congrArg (fun m => D.cat.comp m _) hjv.symm).trans
                      ((D.cat.assoc _ _ _).symm.trans (congrArg (D.cat.comp (colD.cocone.leg k)) lv))
                    have hmid : D.cat.comp (colD.cocone.leg k)
                        ((D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                          (eltDiag Φ (G.obj k))).cocone.leg ⟨x1, (G.map u).app x1 a⟩) =
                        D.cat.comp (colD.cocone.leg k)
                        ((D.colim ⟨elementsCat (G.obj k).psh, (G.obj k).flat⟩
                          (eltDiag Φ (G.obj k))).cocone.leg ⟨x1, (G.map v).app x1 b⟩) := by
                      have hu' : (G.map u).app x1 a = (G.map v).app x1 b := hu
                      rw [hu']
                    exact lhs_eq.trans (hmid.trans rhs_eq.symm))
                  q1 := by
              rw [← hf2]
            exact ((D.cat.assoc _ _ _).symm.trans
              (congrArg (D.cat.comp (colD.cocone.leg r2.1)) hc)).trans hrhs }
  hom_inv I G := by
    let colD := D.colim I (Diagram.mapFunctor (lanFun Φ) G)
    refine colim_hom_uniq colD _ _ (fun i => ?_)
    refine (D.cat.assoc _ _ _).symm.trans ?_
    refine (congrArg (D.cat.comp _) (colD.univ_leg _ _ i)).trans ?_
    refine Eq.trans ?_ (D.cat.id_comp _).symm
    let colGi := D.colim ⟨elementsCat (G.obj i).psh, (G.obj i).flat⟩ (eltDiag Φ (G.obj i))
    refine colim_hom_uniq colGi _ _ (fun p => ?_)
    refine (D.cat.assoc _ _ _).symm.trans ?_
    refine (congrArg (D.cat.comp _) (colGi.univ_leg _ _ p)).trans ?_
    let colInd := (indCat C).colim I G
    let colIndElt := D.colim ⟨elementsCat colInd.apex.psh, colInd.apex.flat⟩
      (eltDiag Φ colInd.apex)
    exact colIndElt.univ_leg colD.apex _ ⟨p.1, Quot.mk _ ⟨i, p.2⟩⟩
  inv_hom I G := by
    let colInd := (indCat C).colim I G
    let colIndElt := D.colim ⟨elementsCat colInd.apex.psh, colInd.apex.flat⟩
      (eltDiag Φ colInd.apex)
    let colD := D.colim I (Diagram.mapFunctor (lanFun Φ) G)
    refine colim_hom_uniq colIndElt _ _ (fun ⟨x, q⟩ => ?_)
    refine (D.cat.assoc _ _ _).symm.trans ?_
    refine (congrArg (D.cat.comp _) (colIndElt.univ_leg _ _ ⟨x, q⟩)).trans ?_
    refine Eq.trans ?_ (D.cat.id_comp _).symm
    induction q using Quot.ind with
    | _ r =>
      dsimp only
      refine (D.cat.assoc _ _ _).trans ?_
      let colGr := D.colim ⟨elementsCat (G.obj r.1).psh, (G.obj r.1).flat⟩ (eltDiag Φ (G.obj r.1))
      refine (congrArg (fun m => D.cat.comp m (colGr.cocone.leg ⟨x, r.2⟩))
        (colD.univ_leg colIndElt.apex _ r.1)).trans ?_
      exact colGr.univ_leg _ _ ⟨x, r.2⟩

private def lanInd {C : SmallCat} {D : FilteredCocompleteCat}
    (Φ : Functor (liftSmallCat C) D.cat) : FilteredFunctor (indCat C) D where
  toFunctor := lanFun Φ
  preserves := lanPreserves Φ

private def lanAdj {C : SmallCat} {D : FilteredCocompleteCat}
    (Φ : Functor (liftSmallCat C) D.cat) (Ψ : Functor (indCat C).cat D.cat) :
    NatTrans (lanInd Φ).toFunctor Ψ ≃ NatTrans Φ (Functor.comp Ψ (yonedaInd C)) where
  toFun α :=
    { app := fun x => D.cat.comp (α.app ((yonedaInd C).obj x))
        ((D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
          (eltDiag Φ ((yonedaInd C).obj x))).cocone.leg ⟨x.down, C.id x.down⟩)
      naturality := fun {x y} f => by
        dsimp only [Functor.comp, lanInd, lanFun, eltCoconeMap] at *
        have hn := α.naturality ((yonedaInd C).map f)
        have hl := (D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
          (eltDiag Φ ((yonedaInd C).obj x))).univ_leg _
          { leg := fun p => (D.colim ⟨elementsCat ((yonedaInd C).obj y).psh,
              ((yonedaInd C).obj y).flat⟩ (eltDiag Φ ((yonedaInd C).obj y))).cocone.leg
              ⟨p.1, ((yonedaInd C).map f).app p.1 p.2⟩
            compat := fun {p q} g =>
              (D.colim ⟨elementsCat ((yonedaInd C).obj y).psh,
                ((yonedaInd C).obj y).flat⟩ (eltDiag Φ ((yonedaInd C).obj y))).cocone.compat
                (i := ⟨p.1, ((yonedaInd C).map f).app p.1 p.2⟩)
                (j := ⟨q.1, ((yonedaInd C).map f).app q.1 q.2⟩)
                ⟨g.1, by rw [← ((yonedaInd C).map f).naturality g.1 q.2, g.2]⟩ }
          ⟨x.down, C.id x.down⟩
        refine (D.cat.assoc _ _ _).trans ?_
        refine (congrArg (fun m => D.cat.comp m _) hn).trans ?_
        refine (D.cat.assoc _ _ _).symm.trans ?_
        refine (congrArg (D.cat.comp _) hl).trans ?_
        dsimp only [yonedaInd]
        let f0 : C.Hom x.down y.down := f
        have hcomp : C.comp f0 (C.id x.down) = f0 := C.comp_id f0
        rw [hcomp]
        have hc := (D.colim ⟨elementsCat ((yonedaInd C).obj y).psh, ((yonedaInd C).obj y).flat⟩
          (eltDiag Φ ((yonedaInd C).obj y))).cocone.compat
          (i := ⟨x.down, f⟩) (j := ⟨y.down, C.id y.down⟩) ⟨f, C.id_comp f⟩
        exact (congrArg (D.cat.comp _) hc.symm).trans (D.cat.assoc _ _ _) }
  invFun β :=
    let mkCocone (F : IndObj C) : Cocone (eltDiag Φ F) (Ψ.obj F) :=
      { leg := fun p => D.cat.comp (Ψ.map (repHom p.2)) (β.app ⟨p.1⟩)
        compat := fun {p q} f => by
          let f' : (liftSmallCat C).Hom ⟨p.1⟩ ⟨q.1⟩ := f.1
          have hn := β.naturality f'
          dsimp only [Functor.comp, eltDiag] at hn ⊢
          refine (D.cat.assoc _ _ _).symm.trans ?_
          refine (congrArg (D.cat.comp (Ψ.map (repHom q.2))) hn.symm).trans ?_
          refine (D.cat.assoc _ _ _).trans ?_
          refine congrArg (fun m => D.cat.comp m (β.app ⟨p.1⟩)) ?_
          refine (Ψ.map_comp _ _).symm.trans (congrArg Ψ.map ?_)
          apply pshHom_ext
          intro z g
          dsimp only [indCat, indRawCat, repHom, yonedaInd]
          let f'' : C.Hom p.1 q.1 := f.1
          rw [F.psh.map_comp f'' g q.2, f.2] }
    { app := fun F => (D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)).univ (Ψ.obj F) (mkCocone F)
      naturality := fun {F G} η => by
        refine colim_hom_uniq (D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)) _ _ (fun p => ?_)
        refine (D.cat.assoc _ _ _).symm.trans ?_
        refine (congrArg (D.cat.comp (Ψ.map η)) (ColimitCocone.univ_leg _ _ _ p)).trans ?_
        refine (D.cat.assoc _ _ _).trans ?_
        let colF := D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)
        let colG := D.colim ⟨elementsCat G.psh, G.flat⟩ (eltDiag Φ G)
        have hcomp : (indCat C).cat.comp η (repHom p.2) = repHom (η.app p.1 p.2) := by
          apply pshHom_ext
          intro z g
          dsimp only [indCat, indRawCat, repHom]
          exact η.naturality g p.2
        have hmap : D.cat.comp (Ψ.map η) (Ψ.map (repHom p.2)) = Ψ.map (repHom (η.app p.1 p.2)) :=
          (Ψ.map_comp _ _).symm.trans (congrArg Ψ.map hcomp)
        refine (congrArg (fun m => D.cat.comp m (β.app ⟨p.1⟩)) hmap).trans ?_
        refine Eq.trans ?_ (D.cat.assoc _ _ _)
        refine Eq.trans ?_ (congrArg (D.cat.comp _)
          (colF.univ_leg _ (eltCoconeMapCocone Φ η) p).symm)
        exact (colG.univ_leg (Ψ.obj G) (mkCocone G) ⟨p.1, η.app p.1 p.2⟩).symm }
  left_inv α := by
    cases α with
    | mk app nat =>
      dsimp only
      congr
      funext F
      let colF := D.colim ⟨elementsCat F.psh, F.flat⟩ (eltDiag Φ F)
      apply colim_hom_uniq colF
      intro p
      rw [colF.univ_leg]
      have hn := nat (repHom p.2)
      have hl := (D.colim ⟨elementsCat ((yonedaInd C).obj ⟨p.1⟩).psh,
        ((yonedaInd C).obj ⟨p.1⟩).flat⟩ (eltDiag Φ ((yonedaInd C).obj ⟨p.1⟩))).univ_leg
        colF.apex (eltCoconeMapCocone Φ (repHom p.2)) ⟨p.1, C.id p.1⟩
      refine (D.cat.assoc _ _ _).trans ?_
      refine (congrArg (fun m => D.cat.comp m _) hn).trans ?_
      refine (D.cat.assoc _ _ _).symm.trans ?_
      refine (congrArg (D.cat.comp (app F)) hl).trans ?_
      have hid : F.psh.map (C.id p.1) p.2 = p.2 := F.psh.map_id p.1 p.2
      dsimp only [eltCoconeMapCocone, repHom]
      rw [hid]
      rfl
  right_inv β := by
    cases β with
    | mk app nat =>
      dsimp only
      congr
      funext x
      have hl := (D.colim ⟨elementsCat ((yonedaInd C).obj x).psh,
        ((yonedaInd C).obj x).flat⟩ (eltDiag Φ ((yonedaInd C).obj x))).univ_leg
        (Ψ.obj ((yonedaInd C).obj x))
        { leg := fun p => D.cat.comp (Ψ.map (repHom p.2)) (app ⟨p.1⟩)
          compat := fun {p q} f => by
            let f' : (liftSmallCat C).Hom ⟨p.1⟩ ⟨q.1⟩ := f.1
            have hn := nat f'
            dsimp only [Functor.comp, eltDiag] at hn ⊢
            refine (D.cat.assoc _ _ _).symm.trans ?_
            refine (congrArg (D.cat.comp (Ψ.map (repHom q.2))) hn.symm).trans ?_
            refine (D.cat.assoc _ _ _).trans ?_
            refine congrArg (fun m => D.cat.comp m (app ⟨p.1⟩)) ?_
            refine (Ψ.map_comp _ _).symm.trans (congrArg Ψ.map ?_)
            apply pshHom_ext
            intro z g
            dsimp only [indCat, indRawCat, repHom, yonedaInd]
            have hf2 : C.comp q.2 f' = p.2 := f.2
            exact (C.assoc q.2 f' g).trans (congrArg (fun m => C.comp m g) hf2) }
        ⟨x.down, C.id x.down⟩
      dsimp only at hl
      refine hl.trans ?_
      have hid : repHom (C := C) (F := (yonedaInd C).obj x) (C.id x.down) =
          (indCat C).cat.id ((yonedaInd C).obj x) := by
        apply pshHom_ext
        intro y g
        exact C.id_comp g
      exact (congrArg (fun m => D.cat.comp m (app x)) ((congrArg Ψ.map hid).trans (Ψ.map_id _))).trans (D.cat.id_comp _)

private def lanUnit {C : SmallCat} {D : FilteredCocompleteCat}
    (Φ : Functor (liftSmallCat C) D.cat) :
    FunctorIso (Functor.comp (lanInd Φ).toFunctor (yonedaInd C)) Φ where
  hom :=
    { app := fun x =>
        (D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
          (eltDiag Φ ((yonedaInd C).obj x))).univ (Φ.obj x)
          { leg := fun p => Φ.map (x := ⟨p.1⟩) (y := x) p.2
            compat := fun {p q} f => by
              dsimp only [eltDiag]
              rw [← Φ.map_comp (x := ⟨p.1⟩) (y := ⟨q.1⟩) (z := x) q.2 f.1]
              exact congrArg (Φ.map (x := ⟨p.1⟩) (y := x)) f.2 }
      naturality := fun {x y} f => by
        refine colim_hom_uniq (D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
          (eltDiag Φ ((yonedaInd C).obj x))) _ _ (fun p => ?_)
        refine (D.cat.assoc _ _ _).symm.trans ?_
        refine (congrArg (D.cat.comp (Φ.map f)) (ColimitCocone.univ_leg _ _ _ p)).trans ?_
        refine (Φ.map_comp (x := ⟨p.1⟩) (y := x) (z := y) f p.2).symm.trans ?_
        have hl := (D.colim ⟨elementsCat ((yonedaInd C).obj y).psh, ((yonedaInd C).obj y).flat⟩
          (eltDiag Φ ((yonedaInd C).obj y))).univ_leg (Φ.obj y)
          { leg := fun q => Φ.map (x := ⟨q.1⟩) (y := y) q.2
            compat := fun {q r} g => by
              dsimp only [eltDiag]
              rw [← Φ.map_comp (x := ⟨q.1⟩) (y := ⟨r.1⟩) (z := y) r.2 g.1]
              exact congrArg (Φ.map (x := ⟨q.1⟩) (y := y)) g.2 }
          ⟨p.1, C.comp f p.2⟩
        let colX := D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
          (eltDiag Φ ((yonedaInd C).obj x))
        refine hl.symm.trans ?_
        refine Eq.trans ?_ (D.cat.assoc _ _ _)
        exact congrArg (D.cat.comp _)
          (colX.univ_leg _ (eltCoconeMapCocone Φ ((yonedaInd C).map f)) p).symm }
  inv :=
    { app := fun x =>
        (D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
          (eltDiag Φ ((yonedaInd C).obj x))).cocone.leg ⟨x.down, C.id x.down⟩
      naturality := fun {x y} f => by
        dsimp only [Functor.comp, lanInd, lanFun, eltCoconeMap] at *
        have hl := (D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
          (eltDiag Φ ((yonedaInd C).obj x))).univ_leg _
          { leg := fun p => (D.colim ⟨elementsCat ((yonedaInd C).obj y).psh,
              ((yonedaInd C).obj y).flat⟩ (eltDiag Φ ((yonedaInd C).obj y))).cocone.leg
              ⟨p.1, ((yonedaInd C).map f).app p.1 p.2⟩
            compat := fun {p q} g =>
              (D.colim ⟨elementsCat ((yonedaInd C).obj y).psh,
                ((yonedaInd C).obj y).flat⟩ (eltDiag Φ ((yonedaInd C).obj y))).cocone.compat
                (i := ⟨p.1, ((yonedaInd C).map f).app p.1 p.2⟩)
                (j := ⟨q.1, ((yonedaInd C).map f).app q.1 q.2⟩)
                ⟨g.1, by rw [← ((yonedaInd C).map f).naturality g.1 q.2, g.2]⟩ }
          ⟨x.down, C.id x.down⟩
        refine hl.trans ?_
        dsimp only [yonedaInd]
        let f0 : C.Hom x.down y.down := f
        have hcomp : C.comp f0 (C.id x.down) = f0 := C.comp_id f0
        rw [hcomp]
        exact ((D.colim ⟨elementsCat ((yonedaInd C).obj y).psh, ((yonedaInd C).obj y).flat⟩
          (eltDiag Φ ((yonedaInd C).obj y))).cocone.compat
          (i := ⟨x.down, f⟩) (j := ⟨y.down, C.id y.down⟩) ⟨f, C.id_comp f⟩).symm }
  hom_inv x := by
    let colX := D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
      (eltDiag Φ ((yonedaInd C).obj x))
    refine colim_hom_uniq colX _ _ (fun p => ?_)
    refine (D.cat.assoc _ _ _).symm.trans ?_
    refine (congrArg (D.cat.comp _) (colX.univ_leg _ _ p)).trans ?_
    exact (colX.cocone.compat (i := p) (j := ⟨x.down, C.id x.down⟩) ⟨p.2, C.id_comp p.2⟩).trans
      (D.cat.id_comp _).symm
  inv_hom x := by
    let colX := D.colim ⟨elementsCat ((yonedaInd C).obj x).psh, ((yonedaInd C).obj x).flat⟩
      (eltDiag Φ ((yonedaInd C).obj x))
    exact (colX.univ_leg _ _ ⟨x.down, C.id x.down⟩).trans (Φ.map_id x)

private def yDiag {C : SmallCat} (F : IndObj C) :
    Diagram (elementsCat F.psh) (indCat C).cat where
  obj p := (yonedaInd C).obj ⟨p.1⟩
  map f := (yonedaInd C).map f.1
  map_id p := (yonedaInd C).map_id ⟨p.1⟩
  map_comp {p q r} g f := (yonedaInd C).map_comp (x := ⟨p.1⟩) (y := ⟨q.1⟩) (z := ⟨r.1⟩) g.1 f.1

private def repColimToF {C : SmallCat} (F : IndObj C) :
    PShHom ((indCat C).colim ⟨elementsCat F.psh, F.flat⟩ (yDiag F)).apex.psh F.psh where
  app x := Quot.lift
    (fun (q : Σ p : Σ c : C.Obj, F.psh.obj c, C.Hom x p.1) => F.psh.map q.2 q.1.2)
    (fun ⟨⟨c1, a1⟩, (g1 : C.Hom x c1)⟩ ⟨⟨c2, a2⟩, (g2 : C.Hom x c2)⟩ ⟨⟨c3, a3⟩, ⟨u, hu⟩, ⟨v, hv⟩, heq⟩ => by
      dsimp only [yDiag, yonedaInd] at heq ⊢
      have h1 : F.psh.map (C.comp u g1) a3 = F.psh.map g1 a1 := by
        rw [F.psh.map_comp, hu]
      have h2 : F.psh.map (C.comp v g2) a3 = F.psh.map g2 a2 := by
        rw [F.psh.map_comp, hv]
      rw [← h1, ← h2, heq])
  naturality f q := by
    induction q using Quot.ind with
    | _ r =>
      dsimp only [indCat, indColimPSh, yDiag, yonedaInd]
      exact F.psh.map_comp r.2 f r.1.2

private def fToRepColim {C : SmallCat} (F : IndObj C) :
    PShHom F.psh ((indCat C).colim ⟨elementsCat F.psh, F.flat⟩ (yDiag F)).apex.psh where
  app x a := Quot.mk _ ⟨⟨x, a⟩, C.id x⟩
  naturality {x y} f a := by
    dsimp only [indCat, indColimPSh, yDiag, yonedaInd]
    rw [C.id_comp]
    exact Quot.sound ⟨⟨y, a⟩, ⟨f, rfl⟩, (elementsCat F.psh).id ⟨y, a⟩, by
      dsimp only [yDiag, yonedaInd, elementsCat]; rw [C.comp_id, C.id_comp]⟩

private theorem repColim_hom_inv {C : SmallCat} (F : IndObj C) :
    (indCat C).cat.comp (fToRepColim F) (repColimToF F) = (indCat C).cat.id _ := by
  apply pshHom_ext
  intro x q
  induction q using Quot.ind with
  | _ r =>
    dsimp only [indCat, indRawCat, repColimToF, fToRepColim]
    exact Quot.sound ⟨r.1, ⟨r.2, rfl⟩, (elementsCat F.psh).id r.1, by
      dsimp only [yDiag, yonedaInd, elementsCat]; rw [C.comp_id, C.id_comp]⟩

private theorem repColim_inv_hom {C : SmallCat} (F : IndObj C) :
    (indCat C).cat.comp (repColimToF F) (fToRepColim F) = (indCat C).cat.id F := by
  apply pshHom_ext
  intro x a
  exact F.psh.map_id x a

private def lanCounit {C : SmallCat} {D : FilteredCocompleteCat}
    (Ψ : FilteredFunctor (indCat C) D) :
    FunctorIso (lanInd (Functor.comp Ψ.toFunctor (yonedaInd C))).toFunctor Ψ.toFunctor where
  hom :=
    { app := fun F =>
        D.cat.comp (Ψ.toFunctor.map (repColimToF F))
          (colimComparison Ψ.toFunctor ⟨elementsCat F.psh, F.flat⟩ (yDiag F))
      naturality := fun {F G} η => by
        dsimp only [lanInd, lanFun, eltCoconeMap] at *
        refine colim_hom_uniq (D.colim ⟨elementsCat F.psh, F.flat⟩
          (eltDiag (Functor.comp Ψ.toFunctor (yonedaInd C)) F)) _ _ (fun p => ?_)
        let colF := D.colim ⟨elementsCat F.psh, F.flat⟩
          (eltDiag (Functor.comp Ψ.toFunctor (yonedaInd C)) F)
        let colG := D.colim ⟨elementsCat G.psh, G.flat⟩
          (eltDiag (Functor.comp Ψ.toFunctor (yonedaInd C)) G)
        have h1 : D.cat.comp (colimComparison Ψ.toFunctor ⟨elementsCat F.psh, F.flat⟩ (yDiag F))
            (colF.cocone.leg p) =
            Ψ.toFunctor.map (((indCat C).colim ⟨elementsCat F.psh, F.flat⟩ (yDiag F)).cocone.leg p) :=
          colF.univ_leg _ _ p
        have h2 : D.cat.comp (colimComparison Ψ.toFunctor ⟨elementsCat G.psh, G.flat⟩ (yDiag G))
            (colG.cocone.leg ⟨p.1, η.app p.1 p.2⟩) =
            Ψ.toFunctor.map (((indCat C).colim ⟨elementsCat G.psh, G.flat⟩
              (yDiag G)).cocone.leg ⟨p.1, η.app p.1 p.2⟩) :=
          colG.univ_leg _ _ ⟨p.1, η.app p.1 p.2⟩
        have hpsh : (indCat C).cat.comp η
            ((indCat C).cat.comp (repColimToF F)
              (((indCat C).colim ⟨elementsCat F.psh, F.flat⟩ (yDiag F)).cocone.leg p)) =
            (indCat C).cat.comp (repColimToF G)
              (((indCat C).colim ⟨elementsCat G.psh, G.flat⟩ (yDiag G)).cocone.leg ⟨p.1, η.app p.1 p.2⟩) := by
          apply pshHom_ext
          intro z g
          dsimp only [indCat, indRawCat, repColimToF]
          exact η.naturality g p.2
        have hlhs : D.cat.comp
            (D.cat.comp (Ψ.toFunctor.map η)
              (D.cat.comp (Ψ.toFunctor.map (repColimToF F))
                (colimComparison Ψ.toFunctor ⟨elementsCat F.psh, F.flat⟩ (yDiag F))))
            (colF.cocone.leg p) =
            Ψ.toFunctor.map ((indCat C).cat.comp η
              ((indCat C).cat.comp (repColimToF F)
                (((indCat C).colim ⟨elementsCat F.psh, F.flat⟩ (yDiag F)).cocone.leg p))) := by
          refine (D.cat.assoc _ _ _).symm.trans ?_
          refine (congrArg (D.cat.comp (Ψ.toFunctor.map η))
            ((D.cat.assoc _ _ _).symm.trans (congrArg (D.cat.comp (Ψ.toFunctor.map (repColimToF F))) h1))).trans ?_
          exact (congrArg (D.cat.comp (Ψ.toFunctor.map η)) (Ψ.toFunctor.map_comp _ _).symm).trans
            (Ψ.toFunctor.map_comp _ _).symm
        have hrhs : D.cat.comp
            (D.cat.comp
              (D.cat.comp (Ψ.toFunctor.map (repColimToF G))
                (colimComparison Ψ.toFunctor ⟨elementsCat G.psh, G.flat⟩ (yDiag G)))
              ((lanInd (Functor.comp Ψ.toFunctor (yonedaInd C))).toFunctor.map η))
            (colF.cocone.leg p) =
            Ψ.toFunctor.map ((indCat C).cat.comp (repColimToF G)
              (((indCat C).colim ⟨elementsCat G.psh, G.flat⟩ (yDiag G)).cocone.leg ⟨p.1, η.app p.1 p.2⟩)) := by
          refine (D.cat.assoc _ _ _).symm.trans ?_
          refine (congrArg (D.cat.comp _) (colF.univ_leg _ _ p)).trans ?_
          exact (D.cat.assoc _ _ _).symm.trans
            ((congrArg (D.cat.comp (Ψ.toFunctor.map (repColimToF G))) h2).trans
              (Ψ.toFunctor.map_comp _ _).symm)
        exact hlhs.trans ((congrArg Ψ.toFunctor.map hpsh).trans hrhs.symm) }
  inv :=
    { app := fun F =>
        D.cat.comp (Ψ.preserves.inv ⟨elementsCat F.psh, F.flat⟩ (yDiag F))
          (Ψ.toFunctor.map (fToRepColim F))
      naturality := fun {F G} η => by
        let I_F : FilteredCat := ⟨elementsCat F.psh, F.flat⟩
        let I_G : FilteredCat := ⟨elementsCat G.psh, G.flat⟩
        have hinv := Ψ.preserves.inv_hom I_F (yDiag F)
        have hhom := Ψ.preserves.hom_inv I_G (yDiag G)
        have hnat_hom : D.cat.comp
            (D.cat.comp (Ψ.toFunctor.map (repColimToF G)) (colimComparison Ψ.toFunctor I_G (yDiag G)))
            ((lanInd (Functor.comp Ψ.toFunctor (yonedaInd C))).toFunctor.map η) =
            D.cat.comp (Ψ.toFunctor.map η)
              (D.cat.comp (Ψ.toFunctor.map (repColimToF F)) (colimComparison Ψ.toFunctor I_F (yDiag F))) := by
          dsimp only [lanInd, lanFun, eltCoconeMap] at *
          refine colim_hom_uniq (D.colim I_F (eltDiag (Functor.comp Ψ.toFunctor (yonedaInd C)) F)) _ _ (fun p => ?_)
          let colF := D.colim I_F (eltDiag (Functor.comp Ψ.toFunctor (yonedaInd C)) F)
          let colG := D.colim I_G (eltDiag (Functor.comp Ψ.toFunctor (yonedaInd C)) G)
          have h1 : D.cat.comp (colimComparison Ψ.toFunctor I_F (yDiag F)) (colF.cocone.leg p) =
              Ψ.toFunctor.map (((indCat C).colim I_F (yDiag F)).cocone.leg p) :=
            colF.univ_leg _ _ p
          have h2 : D.cat.comp (colimComparison Ψ.toFunctor I_G (yDiag G)) (colG.cocone.leg ⟨p.1, η.app p.1 p.2⟩) =
              Ψ.toFunctor.map (((indCat C).colim I_G (yDiag G)).cocone.leg ⟨p.1, η.app p.1 p.2⟩) :=
            colG.univ_leg _ _ ⟨p.1, η.app p.1 p.2⟩
          have hpsh : (indCat C).cat.comp (repColimToF G)
              (((indCat C).colim I_G (yDiag G)).cocone.leg ⟨p.1, η.app p.1 p.2⟩) =
              (indCat C).cat.comp η ((indCat C).cat.comp (repColimToF F)
                (((indCat C).colim I_F (yDiag F)).cocone.leg p)) := by
            apply pshHom_ext
            intro z g
            dsimp only [indCat, indRawCat, repColimToF]
            exact (η.naturality g p.2).symm
          have hl : D.cat.comp
              (D.cat.comp (D.cat.comp (Ψ.toFunctor.map (repColimToF G)) (colimComparison Ψ.toFunctor I_G (yDiag G)))
                ((lanInd (Functor.comp Ψ.toFunctor (yonedaInd C))).toFunctor.map η))
              (colF.cocone.leg p) =
              Ψ.toFunctor.map ((indCat C).cat.comp (repColimToF G)
                (((indCat C).colim I_G (yDiag G)).cocone.leg ⟨p.1, η.app p.1 p.2⟩)) := by
            refine (D.cat.assoc _ _ _).symm.trans ?_
            refine (congrArg (D.cat.comp _) (colF.univ_leg _ _ p)).trans ?_
            exact (D.cat.assoc _ _ _).symm.trans
              ((congrArg (D.cat.comp (Ψ.toFunctor.map (repColimToF G))) h2).trans
                (Ψ.toFunctor.map_comp _ _).symm)
          have hr : D.cat.comp
              (D.cat.comp (Ψ.toFunctor.map η)
                (D.cat.comp (Ψ.toFunctor.map (repColimToF F)) (colimComparison Ψ.toFunctor I_F (yDiag F))))
              (colF.cocone.leg p) =
              Ψ.toFunctor.map ((indCat C).cat.comp η ((indCat C).cat.comp (repColimToF F)
                (((indCat C).colim I_F (yDiag F)).cocone.leg p))) := by
            refine (D.cat.assoc _ _ _).symm.trans ?_
            refine (congrArg (D.cat.comp (Ψ.toFunctor.map η))
              ((D.cat.assoc _ _ _).symm.trans (congrArg (D.cat.comp (Ψ.toFunctor.map (repColimToF F))) h1))).trans ?_
            exact (congrArg (D.cat.comp (Ψ.toFunctor.map η)) (Ψ.toFunctor.map_comp _ _).symm).trans
              (Ψ.toFunctor.map_comp _ _).symm
          exact hl.trans ((congrArg Ψ.toFunctor.map hpsh).trans hr.symm)
        have step1 := congrArg (fun m => D.cat.comp
          (D.cat.comp (Ψ.preserves.inv I_G (yDiag G)) (Ψ.toFunctor.map (fToRepColim G))) m) hnat_hom
        have step2 := congrArg (fun m => D.cat.comp m
          (D.cat.comp (Ψ.preserves.inv I_F (yDiag F)) (Ψ.toFunctor.map (fToRepColim F)))) step1
        have cancelG : D.cat.comp
            (D.cat.comp (Ψ.preserves.inv I_G (yDiag G)) (Ψ.toFunctor.map (fToRepColim G)))
            (D.cat.comp (Ψ.toFunctor.map (repColimToF G)) (colimComparison Ψ.toFunctor I_G (yDiag G))) =
            D.cat.id _ := by
          have hrepG : D.cat.comp (Ψ.toFunctor.map (fToRepColim G)) (Ψ.toFunctor.map (repColimToF G)) =
              D.cat.id _ :=
            (Ψ.toFunctor.map_comp _ _).symm.trans
              ((congrArg Ψ.toFunctor.map (repColim_hom_inv G)).trans (Ψ.toFunctor.map_id _))
          rw [D.cat.assoc, ← D.cat.assoc (Ψ.preserves.inv I_G (yDiag G)), hrepG, D.cat.comp_id, hhom]
        have cancelF : D.cat.comp
            (D.cat.comp (Ψ.toFunctor.map (repColimToF F)) (colimComparison Ψ.toFunctor I_F (yDiag F)))
            (D.cat.comp (Ψ.preserves.inv I_F (yDiag F)) (Ψ.toFunctor.map (fToRepColim F))) =
            D.cat.id _ := by
          have hrepF : D.cat.comp (Ψ.toFunctor.map (repColimToF F)) (Ψ.toFunctor.map (fToRepColim F)) =
              D.cat.id _ :=
            (Ψ.toFunctor.map_comp _ _).symm.trans
              ((congrArg Ψ.toFunctor.map (repColim_inv_hom F)).trans (Ψ.toFunctor.map_id _))
          rw [D.cat.assoc, ← D.cat.assoc (Ψ.toFunctor.map (repColimToF F)), hinv, D.cat.comp_id, hrepF]
        have hlhs : D.cat.comp
            (D.cat.comp (D.cat.comp (Ψ.preserves.inv I_G (yDiag G)) (Ψ.toFunctor.map (fToRepColim G)))
              (D.cat.comp (D.cat.comp (Ψ.toFunctor.map (repColimToF G)) (colimComparison Ψ.toFunctor I_G (yDiag G)))
                ((lanInd (Functor.comp Ψ.toFunctor (yonedaInd C))).toFunctor.map η)))
            (D.cat.comp (Ψ.preserves.inv I_F (yDiag F)) (Ψ.toFunctor.map (fToRepColim F))) =
            D.cat.comp ((lanInd (Functor.comp Ψ.toFunctor (yonedaInd C))).toFunctor.map η)
              (D.cat.comp (Ψ.preserves.inv I_F (yDiag F)) (Ψ.toFunctor.map (fToRepColim F))) := by
          exact congrArg (fun m => D.cat.comp m
            (D.cat.comp (Ψ.preserves.inv I_F (yDiag F)) (Ψ.toFunctor.map (fToRepColim F))))
            ((D.cat.assoc _ _ _).trans ((congrArg (fun m => D.cat.comp m
              ((lanInd (Functor.comp Ψ.toFunctor (yonedaInd C))).toFunctor.map η)) cancelG).trans
              (D.cat.id_comp _)))
        have hrhs : D.cat.comp
            (D.cat.comp (D.cat.comp (Ψ.preserves.inv I_G (yDiag G)) (Ψ.toFunctor.map (fToRepColim G)))
              (D.cat.comp (Ψ.toFunctor.map η)
                (D.cat.comp (Ψ.toFunctor.map (repColimToF F)) (colimComparison Ψ.toFunctor I_F (yDiag F)))))
            (D.cat.comp (Ψ.preserves.inv I_F (yDiag F)) (Ψ.toFunctor.map (fToRepColim F))) =
            D.cat.comp
              (D.cat.comp (Ψ.preserves.inv I_G (yDiag G)) (Ψ.toFunctor.map (fToRepColim G)))
              (Ψ.toFunctor.map η) := by
          rw [← D.cat.assoc (D.cat.comp (Ψ.preserves.inv I_G (yDiag G)) (Ψ.toFunctor.map (fToRepColim G))),
            ← D.cat.assoc (Ψ.toFunctor.map η), cancelF, D.cat.comp_id]
        exact hlhs.symm.trans (step2.trans hrhs) }
  hom_inv F := by
    dsimp only
    have hrep : D.cat.comp (Ψ.toFunctor.map (fToRepColim F)) (Ψ.toFunctor.map (repColimToF F)) =
        D.cat.id _ :=
      (Ψ.toFunctor.map_comp _ _).symm.trans
        ((congrArg Ψ.toFunctor.map (repColim_hom_inv F)).trans (Ψ.toFunctor.map_id _))
    exact (D.cat.assoc _ _ _).trans
      ((congrArg (fun m => D.cat.comp m (colimComparison Ψ.toFunctor ⟨elementsCat F.psh, F.flat⟩ (yDiag F)))
        ((D.cat.assoc _ _ _).symm.trans ((congrArg (D.cat.comp _) hrep).trans (D.cat.comp_id _)))).trans
        (Ψ.preserves.hom_inv ⟨elementsCat F.psh, F.flat⟩ (yDiag F)))
  inv_hom F := by
    dsimp only
    have hrep : D.cat.comp (Ψ.toFunctor.map (repColimToF F)) (Ψ.toFunctor.map (fToRepColim F)) =
        D.cat.id _ :=
      (Ψ.toFunctor.map_comp _ _).symm.trans
        ((congrArg Ψ.toFunctor.map (repColim_inv_hom F)).trans (Ψ.toFunctor.map_id _))
    exact (D.cat.assoc _ _ _).trans
      ((congrArg (fun m => D.cat.comp m (Ψ.toFunctor.map (fToRepColim F)))
        ((D.cat.assoc _ _ _).symm.trans
          ((congrArg (D.cat.comp (Ψ.toFunctor.map (repColimToF F)))
            (Ψ.preserves.inv_hom ⟨elementsCat F.psh, F.flat⟩ (yDiag F))).trans
            (D.cat.comp_id _)))).trans hrep)

private theorem yoneda_compact (C : SmallCat) (c : C.Obj) :
    IsCompact (indCat C) ((yonedaInd C).obj ⟨c⟩) := by
  refine ⟨⟨fun I G => ?_, fun I G => ?_, fun I G => ?_⟩⟩
  · intro η
    let η₀ : PShHom ((yonedaInd C).obj ⟨c⟩).psh (indColimPSh I G) := η
    exact Quot.lift
      (fun (p : Σ i : I.cat.Obj, (G.obj i).psh.obj c) =>
        Quot.mk _ ⟨p.1,
          ({ app := fun z f => (G.obj p.1).psh.map f p.2
             naturality := fun g f => (G.obj p.1).psh.map_comp f g p.2 } :
            PShHom ((yonedaInd C).obj ⟨c⟩).psh (G.obj p.1).psh)⟩)
      (fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, hu⟩ => Quot.sound ⟨k, u, v, by
        apply pshHom_ext
        intro z f
        have hi := (G.map u).naturality f a
        have hj := (G.map v).naturality f b
        change (G.map u).app z ((G.obj i).psh.map f a) = (G.map v).app z ((G.obj j).psh.map f b)
        rw [hi, hj, hu]⟩)
      (η₀.app c (C.id c))
  · funext q
    induction q using Quot.ind with
    | _ r =>
      dsimp only [typeCat, colimComparison, Diagram.mapFunctor, indCat, indColimPSh]
      apply Quot.sound
      refine ⟨r.1, I.cat.id r.1, I.cat.id r.1, ?_⟩
      apply pshHom_ext
      intro z' f'
      let f'' : C.Hom z' c := f'
      have hn' := r.2.naturality f'' (C.id c)
      dsimp only [yonedaInd] at hn'
      change r.2.app z' (C.comp (C.id c) f'') = (G.obj r.1).psh.map f'' (r.2.app c (C.id c)) at hn'
      rw [C.id_comp] at hn'
      change (G.map (I.cat.id r.1)).app z' ((G.obj r.1).psh.map f' (r.2.app c (C.id c))) =
        (G.map (I.cat.id r.1)).app z' (r.2.app z' f')
      rw [hn']
  · funext η
    have hn0 : ∀ (z' : C.Obj) (f' : C.Hom z' c),
        η.app z' f' = (indColimPSh I G).map f' (η.app c (C.id c)) := by
      intro z' f'
      have h := η.naturality f' (C.id c)
      dsimp only [yonedaInd] at h
      change η.app z' (C.comp (C.id c) f') = (indColimPSh I G).map f' (η.app c (C.id c)) at h
      rw [C.id_comp] at h
      exact h
    dsimp only [typeCat, colimComparison, Diagram.mapFunctor, indCat, indColimPSh]
    apply pshHom_ext
    intro z f
    rw [hn0 z f]
    have hq : ∀ q : Quot (ColimRel G c),
        ((Quot.lift
          (fun (p : Σ i : I.cat.Obj, (G.obj i).psh.obj c) =>
            Quot.mk (fun (p q : Σ i : I.cat.Obj, PShHom ((yonedaInd C).obj ⟨c⟩).psh (G.obj i).psh) =>
              ∃ (k : I.cat.Obj) (u : I.cat.Hom p.1 k) (v : I.cat.Hom q.1 k),
                (indCat C).cat.comp (G.map u) p.2 = (indCat C).cat.comp (G.map v) q.2)
              ⟨p.1, ({ app := fun z' f' => (G.obj p.1).psh.map f' p.2
                       naturality := fun g' f' => (G.obj p.1).psh.map_comp f' g' p.2 } :
                PShHom ((yonedaInd C).obj ⟨c⟩).psh (G.obj p.1).psh)⟩)
          (fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, hu⟩ => Quot.sound ⟨k, u, v, by
            apply pshHom_ext
            intro z' f'
            have hi := (G.map u).naturality f' a
            have hj := (G.map v).naturality f' b
            change (G.map u).app z' ((G.obj i).psh.map f' a) =
              (G.map v).app z' ((G.obj j).psh.map f' b)
            rw [hi, hj, hu]⟩) q) |> Quot.lift (fun (p : Σ i : I.cat.Obj, PShHom ((yonedaInd C).obj ⟨c⟩).psh (G.obj i).psh) =>
            ({ app := fun z' f' => Quot.mk (ColimRel G z') ⟨p.1, p.2.app z' f'⟩
               naturality := fun g' f' => by
                 dsimp only [indCat, indColimPSh, yonedaInd]
                 exact congrArg (fun a => Quot.mk (ColimRel G _) ⟨p.1, a⟩) (p.2.naturality g' f') } :
              PShHom ((yonedaInd C).obj ⟨c⟩).psh (indColimPSh I G)))
          (fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, hu⟩ => by
            apply pshHom_ext
            intro z' f'
            exact Quot.sound ⟨k, u, v, by
              have h1 := congrFun (congrArg PShHom.app hu) z'
              exact congrFun h1 f'⟩)).app z f =
          (indColimPSh I G).map f q := by
      intro q
      induction q using Quot.ind with
      | _ p => rfl
    exact hq (η.app c (C.id c))


private theorem finChain_psh_subsingleton {n : Nat} (F : IndObj (finChain n))
    (i : Fin (n + 1)) (a b : F.psh.obj i) : a = b := by
  rcases F.flat.2.1 ⟨i, a⟩ ⟨i, b⟩ with ⟨⟨k, c⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
  have huv : u = v := by cases u; cases v; rfl
  dsimp only at hu hv
  rw [← hu, ← hv, huv]

private theorem exists_nat_max {n : Nat} (F : IndObj (finChain n)) :
    ∀ (m : Nat), m ≤ n →
      (∃ k : Fin (n + 1), k.val ≤ m ∧ Nonempty (F.psh.obj k)) →
      ∃ kMax : Fin (n + 1), kMax.val ≤ m ∧ Nonempty (F.psh.obj kMax) ∧
        ∀ j : Fin (n + 1), j.val ≤ m → Nonempty (F.psh.obj j) → j.val ≤ kMax.val
  | 0, _hm, ⟨k, hk, hp⟩ => by
    have h0 : k.val = 0 := by omega
    refine ⟨k, hk, hp, fun j hj _ => ?_⟩
    omega
  | m + 1, hm, h => by
    by_cases htop : Nonempty (F.psh.obj ⟨m + 1, Nat.lt_succ_of_le hm⟩)
    · exact ⟨⟨m + 1, Nat.lt_succ_of_le hm⟩, Nat.le_refl _, htop, fun j hj _ => hj⟩
    · have hsub : ∃ k : Fin (n + 1), k.val ≤ m ∧ Nonempty (F.psh.obj k) := by
        rcases h with ⟨k, hk, hp⟩
        by_cases heq : k.val = m + 1
        · exfalso
          apply htop
          have hk' : k = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext heq
          rw [← hk']
          exact hp
        · exact ⟨k, by omega, hp⟩
      rcases exists_nat_max F m (Nat.le_of_succ_le hm) hsub with ⟨kMax, hkMax, hpMax, hmax⟩
      refine ⟨kMax, Nat.le_trans hkMax (Nat.le_succ m), hpMax, fun j hj hpj => ?_⟩
      by_cases heq : j.val = m + 1
      · exfalso
        apply htop
        have hj' : j = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext heq
        rw [← hj']
        exact hpj
      · exact hmax j (by omega) hpj

private noncomputable def finChainKMax {n : Nat} (F : IndObj (finChain n)) : Fin (n + 1) :=
  Classical.choose <| exists_nat_max F n (Nat.le_refl n) <| by
    rcases F.flat.1 with ⟨⟨k, a⟩⟩
    exact ⟨k, Nat.le_of_lt_succ k.isLt, ⟨a⟩⟩

private theorem finChainKMax_nonempty {n : Nat} (F : IndObj (finChain n)) :
    Nonempty (F.psh.obj (finChainKMax F)) :=
  (Classical.choose_spec <| exists_nat_max F n (Nat.le_refl n) <| by
    rcases F.flat.1 with ⟨⟨k, a⟩⟩
    exact ⟨k, Nat.le_of_lt_succ k.isLt, ⟨a⟩⟩).2.1

private theorem finChainKMax_max {n : Nat} (F : IndObj (finChain n))
    (j : Fin (n + 1)) (hj : Nonempty (F.psh.obj j)) :
    j.val ≤ (finChainKMax F).val :=
  (Classical.choose_spec <| exists_nat_max F n (Nat.le_refl n) <| by
    rcases F.flat.1 with ⟨⟨k, a⟩⟩
    exact ⟨k, Nat.le_of_lt_succ k.isLt, ⟨a⟩⟩).2.2 j (Nat.le_of_lt_succ j.isLt) hj

private noncomputable def finChain_equiv_ind (n : Nat) :
    CatEquiv (liftSmallCat (finChain n)) (indCat (finChain n)).cat where
  toFun := yonedaInd (finChain n)
  invFun :=
    { obj := fun F => ⟨finChainKMax F⟩
      map := fun {F G} η =>
        ⟨finChainKMax_max G (finChainKMax F)
          (Nonempty.map (η.app (finChainKMax F)) (finChainKMax_nonempty F))⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso :=
    { hom :=
        { app := fun x =>
            ⟨(Classical.choice (finChainKMax_nonempty ((yonedaInd (finChain n)).obj x))).down⟩
          naturality := fun _ => rfl }
      inv :=
        { app := fun x =>
            ⟨finChainKMax_max ((yonedaInd (finChain n)).obj x) x.down ⟨⟨Nat.le_refl x.down.val⟩⟩⟩
          naturality := fun _ => rfl }
      hom_inv := fun _ => rfl
      inv_hom := fun _ => rfl }
  counitIso :=
    { hom :=
        { app := fun F => repHom (Classical.choice (finChainKMax_nonempty F))
          naturality := fun {F G} η => by
            apply pshHom_ext
            intro y f
            exact finChain_psh_subsingleton G y _ _ }
      inv :=
        { app := fun F =>
            { app := fun y a => ⟨finChainKMax_max F y ⟨a⟩⟩
              naturality := fun _ _ => rfl }
          naturality := fun _ => by
            apply pshHom_ext
            intro _ _
            rfl }
      hom_inv := fun F => by
        apply pshHom_ext
        intro y f
        cases f
        rfl
      inv_hom := fun F => by
        apply pshHom_ext
        intro y a
        exact finChain_psh_subsingleton F y _ _ }

private theorem natChain_no_terminal : ¬ HasTerminal (liftSmallCat natChain) := by
  rintro ⟨t, ht⟩
  let t0 : Nat := t.down
  rcases (ht ⟨t0 + 1⟩).1 with ⟨⟨h⟩⟩
  exact Nat.not_succ_le_self t0 h

private def natTermPSh : PSh natChain where
  obj _ := PUnit
  map _ _ := PUnit.unit
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

private def natTermInd : IndObj natChain where
  psh := natTermPSh
  flat :=
    ⟨⟨⟨(0 : Nat), PUnit.unit⟩⟩,
     fun ⟨(i : Nat), _⟩ ⟨(j : Nat), _⟩ =>
       ⟨⟨i + j, PUnit.unit⟩, ⟨⟨⟨Nat.le_add_right i j⟩, rfl⟩⟩, ⟨⟨⟨Nat.le_add_left j i⟩, rfl⟩⟩⟩,
     fun {_p1 p2} _ _ => ⟨p2, (elementsCat natTermPSh).id p2, Subtype.ext rfl⟩⟩

private theorem ind_natChain_has_terminal : HasTerminal (indCat natChain).cat := by
  refine ⟨natTermInd, fun F => ⟨⟨{ app := fun _ _ => PUnit.unit, naturality := fun _ _ => rfl }⟩, ?_⟩⟩
  intro f g
  apply pshHom_ext
  intro _ _
  rfl

theorem main_proof :
    ∃ (ind : SmallCat → FilteredCocompleteCat)
      (y : ∀ C : SmallCat, Functor (liftSmallCat C) (ind C).cat),
      (∀ (C : SmallCat) (D : FilteredCocompleteCat),
        ∃ lan : Functor (liftSmallCat C) D.cat → FilteredFunctor (ind C) D,
          (∀ (Φ : Functor (liftSmallCat C) D.cat) (Ψ : Functor (ind C).cat D.cat),
            Nonempty (NatTrans (lan Φ).toFunctor Ψ ≃ NatTrans Φ (Functor.comp Ψ (y C)))) ∧
          (∀ Φ : Functor (liftSmallCat C) D.cat,
            Nonempty (FunctorIso (Functor.comp (lan Φ).toFunctor (y C)) Φ)) ∧
          (∀ Ψ : FilteredFunctor (ind C) D,
            Nonempty (FunctorIso (lan (Functor.comp Ψ.toFunctor (y C))).toFunctor Ψ.toFunctor))) ∧
      (∀ (C : SmallCat) (c : C.Obj), IsCompact (ind C) ((y C).obj ⟨c⟩)) ∧
      ((∀ n : Nat, Nonempty (CatEquiv (liftSmallCat (finChain n)) (ind (finChain n)).cat)) ∧
        ¬ HasTerminal (liftSmallCat natChain) ∧
        HasTerminal (ind natChain).cat) := by
  refine ⟨indCat, yonedaInd, ?_, yoneda_compact, ?_⟩
  · intro C D
    exact ⟨lanInd, fun Φ Ψ => ⟨lanAdj Φ Ψ⟩, fun Φ => ⟨lanUnit Φ⟩, fun Ψ => ⟨lanCounit Ψ⟩⟩
  · exact ⟨fun n => ⟨finChain_equiv_ind n⟩, natChain_no_terminal, ind_natChain_has_terminal⟩

end OMA.P_mo_500353

theorem OMA.solution : type_of% @OMA.S_mo_500353.main :=
  OMA.P_mo_500353.main_proof
