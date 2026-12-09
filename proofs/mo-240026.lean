import OMAStatements.S_mo_240026

/-!
# Proof of `mo-240026`: Expressing the Stack of Sheaves with Strict 1-Limits

Purely constructive proof (zero `Classical.choice`, depending only on
`[propext, Quot.sound]`).
-/

namespace OMA.P_mo_240026

open OMA.S_mo_240026

/-! ## Helper Lemmas for `Iso`, `castHom`, and `Functor` -/

private def isoId (C : SmallCat) (a : C.Obj) : Iso C a a where
  hom := C.id a
  inv := C.id a
  inv_hom := C.id_comp (C.id a)
  hom_inv := C.id_comp (C.id a)

private def isoComp (C : SmallCat) {a b c : C.Obj}
    (g : Iso C b c) (f : Iso C a b) : Iso C a c where
  hom := C.comp g.hom f.hom
  inv := C.comp f.inv g.inv
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc g.inv, g.inv_hom, C.id_comp, f.inv_hom]
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc f.hom, f.hom_inv, C.id_comp, g.hom_inv]

private def castIso (C : SmallCat) {a a' b b' : C.Obj}
    (ha : a = a') (hb : b = b') (e : Iso C a b) : Iso C a' b' where
  hom := castHom C ha hb e.hom
  inv := castHom C hb ha e.inv
  inv_hom := by subst ha; subst hb; exact e.inv_hom
  hom_inv := by subst ha; subst hb; exact e.hom_inv

private theorem functor_ext {C D : SmallCat} {F G : Functor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {a b : C.Obj} (f : C.Hom a b),
      castHom D (congrFun hobj a) (congrFun hobj b) (F.map f) = G.map f) :
    F = G := by
  cases F with
  | mk Fo Fm Fmi Fmc =>
    cases G with
    | mk Go Gm Gmi Gmc =>
      dsimp only at hobj hmap
      subst hobj
      have hm : @Fm = @Gm := by
        funext a b f
        exact hmap f
      subst hm
      rfl

private theorem functor_map_iso_inv {A C : SmallCat} (F : Functor A C)
    {a a' : A.Obj} {c : C.Obj} (e : Iso A a a') (θ : Iso C (F.obj a) c)
    (hc : F.obj a' = c)
    (h : castHom C rfl hc (F.map e.hom) = θ.hom) :
    castHom C hc rfl (F.map e.inv) = θ.inv := by
  have aux : ∀ {u v : C.Obj} (hu : u = v)
      (f : C.Hom (F.obj a) u) (g : C.Hom u (F.obj a))
      (hfg : C.comp g f = C.id (F.obj a))
      (θ : Iso C (F.obj a) v),
      castHom C rfl hu f = θ.hom → castHom C hu rfl g = θ.inv := by
    intro u v hu f g hfg θ hf
    subst hu
    dsimp only [castHom] at hf ⊢
    calc g = C.comp g (C.id u) := (C.comp_id g).symm
      _ = C.comp g (C.comp θ.hom θ.inv) := by rw [θ.hom_inv]
      _ = C.comp (C.comp g f) θ.inv := by rw [hf, C.comp_assoc]
      _ = C.comp (C.id (F.obj a)) θ.inv := by rw [hfg]
      _ = θ.inv := C.id_comp θ.inv
  have hfg : C.comp (F.map e.inv) (F.map e.hom) = C.id (F.obj a) := by
    rw [← F.map_comp, e.inv_hom, F.map_id]
  exact aux hc (F.map e.hom) (F.map e.inv) hfg θ h

/-! ## Part 1: Joyal–Street Isofibration Theorem -/

theorem joyal_street_isofibration {A B C : SmallCat}
    (F : Functor A C) (G : Functor B C) (I : ClovenIsofibration F) :
    ∃ (E : CatEquiv (StrictPullback F G) (PseudoPullback F G)),
      E.toF = strictToPseudo F G := by
  let invF : Functor (PseudoPullback F G) (StrictPullback F G) :=
    { obj := fun x =>
        { fst := I.liftObj x.fst (G.obj x.snd) x.iso
          snd := x.snd
          eq := I.liftObj_eq x.fst (G.obj x.snd) x.iso }
      map := fun {x y} u =>
        let ex := I.liftIso x.fst (G.obj x.snd) x.iso
        let ey := I.liftIso y.fst (G.obj y.snd) y.iso
        { fst := A.comp ey.hom (A.comp u.fst ex.inv)
          snd := u.snd
          compat := by
            rw [F.map_comp, F.map_comp]
            have h1 := I.liftHom_eq y.fst (G.obj y.snd) y.iso
            have h2 := functor_map_iso_inv F ex x.iso
              (I.liftObj_eq x.fst (G.obj x.snd) x.iso)
              (I.liftHom_eq x.fst (G.obj x.snd) x.iso)
            have aux : ∀ {ax ay bx by' : C.Obj}
                (hx : ax = bx) (hy : ay = by')
                (eym : C.Hom (F.obj y.fst) ay) (exm : C.Hom ax (F.obj x.fst))
                (fu : C.Hom (F.obj x.fst) (F.obj y.fst))
                (gv : C.Hom bx by')
                (φx : Iso C (F.obj x.fst) bx) (φy : Iso C (F.obj y.fst) by'),
                castHom C rfl hy eym = φy.hom →
                castHom C hx rfl exm = φx.inv →
                C.comp gv φx.hom = C.comp φy.hom fu →
                castHom C hx hy (C.comp eym (C.comp fu exm)) = gv := by
              intro _ _ _ _ hx hy eym exm fu gv φx φy heym hexm hcompat
              subst hx; subst hy
              dsimp only [castHom] at heym hexm ⊢
              rw [heym, hexm, ← C.comp_assoc, ← hcompat, C.comp_assoc, φx.hom_inv, C.comp_id]
            exact aux (I.liftObj_eq x.fst (G.obj x.snd) x.iso)
              (I.liftObj_eq y.fst (G.obj y.snd) y.iso)
              (F.map ey.hom) (F.map ex.inv) (F.map u.fst) (G.map u.snd)
              x.iso y.iso h1 h2 u.compat }
      map_id := fun x => by
        dsimp only [StrictPullback, PseudoPullback]
        congr 1
        exact (congrArg (A.comp _) (A.id_comp _)).trans
          (I.liftIso x.fst (G.obj x.snd) x.iso).hom_inv
      map_comp := fun {x y z} v u => by
        dsimp only [StrictPullback, PseudoPullback]
        congr 1
        have hcomp : ∀ {a1 a2 a3 b1 b2 b3 : A.Obj}
            (e1 : Iso A a1 b1) (e2 : Iso A a2 b2) (e3 : Iso A a3 b3)
            (f : A.Hom a1 a2) (g : A.Hom a2 a3),
            A.comp e3.hom (A.comp (A.comp g f) e1.inv) =
              A.comp (A.comp e3.hom (A.comp g e2.inv)) (A.comp e2.hom (A.comp f e1.inv)) := by
          intro _ _ _ _ _ _ e1 e2 e3 f g
          rw [A.comp_assoc, A.comp_assoc e3.hom, ← A.comp_assoc (A.comp g e2.inv),
            A.comp_assoc g, e2.inv_hom, A.comp_id]
        exact hcomp (I.liftIso x.fst (G.obj x.snd) x.iso)
          (I.liftIso y.fst (G.obj y.snd) y.iso)
          (I.liftIso z.fst (G.obj z.snd) z.iso) u.fst v.fst }
  let unitIso : NatIso (idF (StrictPullback F G)) (compF invF (strictToPseudo F G)) :=
    { app := fun x =>
        let e := I.liftIso x.fst (G.obj x.snd) (eqToIso C x.eq)
        have hhom := I.liftHom_eq x.fst (G.obj x.snd) (eqToIso C x.eq)
        have hinv := functor_map_iso_inv F e (eqToIso C x.eq)
          (I.liftObj_eq x.fst (G.obj x.snd) (eqToIso C x.eq)) hhom
        { hom :=
            { fst := e.hom
              snd := B.id x.snd
              compat := by
                have aux : ∀ {u v w : C.Obj} (h1 : u = w) (h2 : v = w)
                    (f : C.Hom u v),
                    castHom C rfl h2 f = (eqToIso C h1).hom →
                    castHom C h1 h2 f = C.id w := by
                  intro _ _ _ h1 h2 f hf
                  subst h1; subst h2
                  exact hf
                exact (aux x.eq (I.liftObj_eq x.fst (G.obj x.snd) (eqToIso C x.eq))
                  (F.map e.hom) hhom).trans (G.map_id x.snd).symm }
          inv :=
            { fst := e.inv
              snd := B.id x.snd
              compat := by
                have aux : ∀ {u v w : C.Obj} (h1 : u = w) (h2 : v = w)
                    (g : C.Hom v u),
                    castHom C h2 rfl g = (eqToIso C h1).inv →
                    castHom C h2 h1 g = C.id w := by
                  intro _ _ _ h1 h2 g hg
                  subst h1; subst h2
                  exact hg
                exact (aux x.eq (I.liftObj_eq x.fst (G.obj x.snd) (eqToIso C x.eq))
                  (F.map e.inv) hinv).trans (G.map_id x.snd).symm }
          inv_hom := by
            dsimp only [StrictPullback]
            congr 1
            · exact e.inv_hom
            · exact B.id_comp (B.id x.snd)
          hom_inv := by
            dsimp only [StrictPullback]
            congr 1
            · exact e.hom_inv
            · exact B.id_comp (B.id x.snd) }
      naturality := fun {x y} u => by
        dsimp only [idF, compF, StrictPullback]
        congr 1
        · have hnat : ∀ {a1 a2 b1 b2 : A.Obj}
              (e1 : Iso A a1 b1) (e2 : Iso A a2 b2) (f : A.Hom a1 a2),
              A.comp e2.hom f = A.comp (A.comp e2.hom (A.comp f e1.inv)) e1.hom := by
            intro _ _ _ _ e1 e2 f
            rw [A.comp_assoc, A.comp_assoc, e1.inv_hom, A.comp_id]
          exact hnat (I.liftIso x.fst (G.obj x.snd) (eqToIso C x.eq))
            (I.liftIso y.fst (G.obj y.snd) (eqToIso C y.eq)) u.fst
        · exact (B.id_comp u.snd).trans (B.comp_id u.snd).symm }
  let counitIso : NatIso (compF (strictToPseudo F G) invF) (idF (PseudoPullback F G)) :=
    { app := fun x =>
        let e := I.liftIso x.fst (G.obj x.snd) x.iso
        have hhom := I.liftHom_eq x.fst (G.obj x.snd) x.iso
        have hinv := functor_map_iso_inv F e x.iso
          (I.liftObj_eq x.fst (G.obj x.snd) x.iso) hhom
        { hom :=
            { fst := e.inv
              snd := B.id x.snd
              compat := by
                have aux : ∀ {u : C.Obj} (h : u = G.obj x.snd) (g : C.Hom u (F.obj x.fst)),
                    castHom C h rfl g = x.iso.inv →
                    (eqToIso C h).hom = C.comp x.iso.hom g := by
                  intro _ h g hg
                  subst h
                  dsimp only [eqToIso, castHom] at hg ⊢
                  rw [hg, x.iso.hom_inv]
                exact (congrArg (fun t => C.comp t (eqToIso C (I.liftObj_eq x.fst (G.obj x.snd) x.iso)).hom)
                    (G.map_id x.snd)).trans
                  ((C.id_comp _).trans
                    (aux (I.liftObj_eq x.fst (G.obj x.snd) x.iso) (F.map e.inv) hinv)) }
          inv :=
            { fst := e.hom
              snd := B.id x.snd
              compat := by
                have aux : ∀ {u : C.Obj} (h : u = G.obj x.snd) (f : C.Hom (F.obj x.fst) u),
                    castHom C rfl h f = x.iso.hom →
                    x.iso.hom = C.comp (eqToIso C h).hom f := by
                  intro _ h f hf
                  subst h
                  dsimp only [eqToIso, castHom] at hf ⊢
                  rw [hf, C.id_comp]
                exact (congrArg (fun t => C.comp t x.iso.hom) (G.map_id x.snd)).trans
                  ((C.id_comp x.iso.hom).trans
                    (aux (I.liftObj_eq x.fst (G.obj x.snd) x.iso) (F.map e.hom) hhom)) }
          inv_hom := by
            dsimp only [PseudoPullback]
            congr 1
            · exact e.hom_inv
            · exact B.id_comp (B.id x.snd)
          hom_inv := by
            dsimp only [PseudoPullback]
            congr 1
            · exact e.inv_hom
            · exact B.id_comp (B.id x.snd) }
      naturality := fun {x y} u => by
        dsimp only [idF, compF, PseudoPullback]
        congr 1
        · let ex := I.liftIso x.fst (G.obj x.snd) x.iso
          let ey := I.liftIso y.fst (G.obj y.snd) y.iso
          change A.comp ey.inv (A.comp ey.hom (A.comp u.fst ex.inv)) = A.comp u.fst ex.inv
          rw [← A.comp_assoc, ey.inv_hom, A.id_comp]
        · exact (B.id_comp u.snd).trans (B.comp_id u.snd).symm }
  exact ⟨{ toF := strictToPseudo F G, invF := invF, unitIso := unitIso, counitIso := counitIso }, rfl⟩

/-! ## Part 2 & 3: Canonical Isofibration Replacement `IsoComma F` & Strict Pullback Iso -/

private structure IsoCommaObj {A C : SmallCat} (F : Functor A C) where
  fst : A.Obj
  snd : C.Obj
  iso : Iso C (F.obj fst) snd

private structure IsoCommaHom {A C : SmallCat} {F : Functor A C}
    (x y : IsoCommaObj F) where
  fst : A.Hom x.fst y.fst
  snd : C.Hom x.snd y.snd
  compat : C.comp snd x.iso.hom = C.comp y.iso.hom (F.map fst)

private def IsoComma {A C : SmallCat} (F : Functor A C) : SmallCat where
  Obj := IsoCommaObj F
  Hom := IsoCommaHom
  id x :=
    { fst := A.id x.fst
      snd := C.id x.snd
      compat := by rw [F.map_id, C.id_comp, C.comp_id] }
  comp g f :=
    { fst := A.comp g.fst f.fst
      snd := C.comp g.snd f.snd
      compat := by
        rw [F.map_comp, C.comp_assoc, f.compat, ← C.comp_assoc, g.compat, C.comp_assoc] }
  id_comp f := by cases f; simp only [A.id_comp, C.id_comp]
  comp_id f := by cases f; simp only [A.comp_id, C.comp_id]
  comp_assoc h g f := by cases h; cases g; cases f; simp only [A.comp_assoc, C.comp_assoc]

private def isoCommaEquiv {A C : SmallCat} (F : Functor A C) :
    CatEquiv A (IsoComma F) where
  toF :=
    { obj := fun a => ⟨a, F.obj a, isoId C (F.obj a)⟩
      map := fun f =>
        { fst := f
          snd := F.map f
          compat := (C.comp_id (F.map f)).trans (C.id_comp (F.map f)).symm }
      map_id := fun a => by
        dsimp only [IsoComma]
        congr 1
        exact F.map_id a
      map_comp := fun g f => by
        dsimp only [IsoComma]
        congr 1
        exact F.map_comp g f }
  invF :=
    { obj := fun x => x.fst
      map := fun u => u.fst
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso :=
    { app := fun a => isoId A a
      naturality := fun f => (A.id_comp f).trans (A.comp_id f).symm }
  counitIso :=
    { app := fun x =>
        { hom :=
            { fst := A.id x.fst
              snd := x.iso.hom
              compat :=
                (C.comp_id x.iso.hom).trans
                  ((C.comp_id x.iso.hom).symm.trans
                    (congrArg (C.comp x.iso.hom) (F.map_id x.fst).symm)) }
          inv :=
            { fst := A.id x.fst
              snd := x.iso.inv
              compat :=
                x.iso.inv_hom.trans
                  ((C.id_comp (C.id (F.obj x.fst))).symm.trans
                    (congrArg (C.comp (C.id (F.obj x.fst))) (F.map_id x.fst).symm)) }
          inv_hom := by
            dsimp only [IsoComma]
            congr 1
            · exact A.id_comp (A.id x.fst)
            · exact x.iso.inv_hom
          hom_inv := by
            dsimp only [IsoComma]
            congr 1
            · exact A.id_comp (A.id x.fst)
            · exact x.iso.hom_inv }
      naturality := fun u => by
        dsimp only [idF, compF, IsoComma]
        congr 1
        · rw [A.id_comp, A.comp_id]
        · exact u.compat.symm }

private def isoCommaProj {A C : SmallCat} (F : Functor A C) :
    Functor (IsoComma F) C where
  obj x := x.snd
  map u := u.snd
  map_id _ := rfl
  map_comp _ _ := rfl

private def isoCommaProj_isofib {A C : SmallCat} (F : Functor A C) :
    ClovenIsofibration (isoCommaProj F) where
  liftObj x c' ψ := ⟨x.fst, c', isoComp C ψ x.iso⟩
  liftIso x c' ψ :=
    { hom :=
        { fst := A.id x.fst
          snd := ψ.hom
          compat := by rw [F.map_id, C.comp_id]; rfl }
      inv :=
        { fst := A.id x.fst
          snd := ψ.inv
          compat :=
            ((C.comp_assoc ψ.inv ψ.hom x.iso.hom).symm.trans
              ((congrArg (fun t => C.comp t x.iso.hom) ψ.inv_hom).trans
                (C.id_comp x.iso.hom))).trans
              ((C.comp_id x.iso.hom).symm.trans
                (congrArg (C.comp x.iso.hom) (F.map_id x.fst).symm)) }
      inv_hom := by
        change IsoCommaHom.mk (A.comp (A.id x.fst) (A.id x.fst)) (C.comp ψ.inv ψ.hom) _ =
          IsoCommaHom.mk (A.id x.fst) (C.id x.snd) _
        congr 1
        · exact A.id_comp (A.id x.fst)
        · exact ψ.inv_hom
      hom_inv := by
        dsimp only [IsoComma]
        congr 1
        · exact A.id_comp (A.id x.fst)
        · exact ψ.hom_inv }
  liftObj_eq _ _ _ := rfl
  liftHom_eq _ _ _ := rfl

theorem canonical_isofibration_replacement {A C : SmallCat} (F : Functor A C) :
    ∃ (Atilde : SmallCat) (J : CatEquiv A Atilde) (Ftilde : Functor Atilde C),
      Nonempty (ClovenIsofibration Ftilde) ∧
      compF Ftilde J.toF = F :=
  ⟨IsoComma F, isoCommaEquiv F, isoCommaProj F, ⟨isoCommaProj_isofib F⟩, rfl⟩

theorem pseudopullback_as_strict_pullback {A B C : SmallCat}
    (F : Functor A C) (G : Functor B C) :
    ∃ (Atilde : SmallCat) (J : CatEquiv A Atilde) (Ftilde : Functor Atilde C),
      Nonempty (ClovenIsofibration Ftilde) ∧
      compF Ftilde J.toF = F ∧
      Nonempty (StrictCatIso (StrictPullback Ftilde G) (PseudoPullback F G)) := by
  refine ⟨IsoComma F, isoCommaEquiv F, isoCommaProj F, ⟨isoCommaProj_isofib F⟩, rfl, ?_⟩
  let toF : Functor (StrictPullback (isoCommaProj F) G) (PseudoPullback F G) :=
    { obj := fun x =>
        { fst := x.fst.fst
          snd := x.snd
          iso := castIso C rfl x.eq x.fst.iso }
      map := fun {x y} u =>
        { fst := u.fst.fst
          snd := u.snd
          compat := by
            have aux : ∀ {cx cy gx gy : C.Obj} (hx : cx = gx) (hy : cy = gy)
                (φx : Iso C (F.obj x.fst.fst) cx) (φy : Iso C (F.obj y.fst.fst) cy)
                (w : C.Hom cx cy) (gv : C.Hom gx gy),
                castHom C hx hy w = gv →
                C.comp w φx.hom = C.comp φy.hom (F.map u.fst.fst) →
                C.comp gv (castIso C rfl hx φx).hom =
                  C.comp (castIso C rfl hy φy).hom (F.map u.fst.fst) := by
              intro _ _ _ _ hx hy _ _ _ _ hw hc
              subst hx; subst hy
              dsimp only [castIso, castHom] at hw ⊢
              rw [← hw, hc]
            exact aux x.eq y.eq x.fst.iso y.fst.iso u.fst.snd (G.map u.snd) u.compat u.fst.compat }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let invF : Functor (PseudoPullback F G) (StrictPullback (isoCommaProj F) G) :=
    { obj := fun x =>
        { fst := ⟨x.fst, G.obj x.snd, x.iso⟩
          snd := x.snd
          eq := rfl }
      map := fun u =>
        { fst := ⟨u.fst, G.map u.snd, u.compat⟩
          snd := u.snd
          compat := rfl }
      map_id := fun x => by
        dsimp only [StrictPullback, IsoComma]
        congr 1
        · congr 1
          exact G.map_id x.snd
      map_comp := fun v u => by
        dsimp only [StrictPullback, IsoComma]
        congr 1
        · congr 1
          exact G.map_comp v.snd u.snd }
  have h_inv_to : compF invF toF = idF (StrictPullback (isoCommaProj F) G) := by
    refine functor_ext ?_ ?_
    · funext x
      rcases x with ⟨⟨a, c, θ⟩, b, h⟩
      dsimp only [compF, idF, invF, toF, isoCommaProj] at h ⊢
      subst h
      rfl
    · intro x y u
      rcases x with ⟨⟨xa, xc, xθ⟩, xb, hx⟩
      rcases y with ⟨⟨ya, yc, yθ⟩, yb, hy⟩
      rcases u with ⟨⟨ua, uc, ucomp⟩, ub, hcompat⟩
      dsimp only [isoCommaProj, castHom] at hx hy hcompat
      subst hx; subst hy
      dsimp only [compF, idF, invF, toF, castHom] at hcompat ⊢
      congr 1
      congr 1
      exact hcompat.symm
  have h_to_inv : compF toF invF = idF (PseudoPullback F G) :=
    functor_ext rfl (fun _ => rfl)
  exact ⟨{ toF := toF, invF := invF, inv_to := h_inv_to, to_inv := h_to_inv }⟩

/-! ## Part 4: Multi-Index Stack Cocycle Descent as a Strict 1-Equalizer in `Cat` -/

private structure PreDescentObj (D : DescentDatum) where
  obj : (i : D.I) → (D.C1 i).Obj
  trans : (i j : D.I) →
    Iso (D.C2 i j) ((D.rL i j).obj (obj i)) ((D.rR i j).obj (obj j))

private structure PreDescentHom (D : DescentDatum) (x y : PreDescentObj D) where
  mor : (i : D.I) → (D.C1 i).Hom (x.obj i) (y.obj i)
  compat : ∀ i j,
    (D.C2 i j).comp ((D.rR i j).map (mor j)) (x.trans i j).hom =
      (D.C2 i j).comp (y.trans i j).hom ((D.rL i j).map (mor i))

private def PreDescentCat (D : DescentDatum) : SmallCat where
  Obj := PreDescentObj D
  Hom := PreDescentHom D
  id x :=
    { mor := fun i => (D.C1 i).id (x.obj i)
      compat := fun i j => by
        rw [(D.rR i j).map_id, (D.rL i j).map_id,
          (D.C2 i j).id_comp, (D.C2 i j).comp_id] }
  comp g f :=
    { mor := fun i => (D.C1 i).comp (g.mor i) (f.mor i)
      compat := fun i j => by
        rw [(D.rR i j).map_comp, (D.rL i j).map_comp,
          (D.C2 i j).comp_assoc, f.compat, ← (D.C2 i j).comp_assoc,
          g.compat, (D.C2 i j).comp_assoc] }
  id_comp f := by cases f; congr; funext i; exact (D.C1 i).id_comp _
  comp_id f := by cases f; congr; funext i; exact (D.C1 i).comp_id _
  comp_assoc h g f := by cases h; cases g; cases f; congr; funext i; exact (D.C1 i).comp_assoc _ _ _

private structure ArrObj (C : SmallCat) where
  dom : C.Obj
  cod : C.Obj
  arr : C.Hom dom cod

private structure ArrHom (C : SmallCat) (x y : ArrObj C) where
  domMor : C.Hom x.dom y.dom
  codMor : C.Hom x.cod y.cod
  sq : C.comp codMor x.arr = C.comp y.arr domMor

private theorem arrHom_ext {C : SmallCat} {x y : ArrObj C} {f g : ArrHom C x y}
    (h1 : f.domMor = g.domMor) (h2 : f.codMor = g.codMor) : f = g := by
  cases f; cases g; cases h1; cases h2; rfl

private structure TargetObj (D : DescentDatum) where
  diag : (i : D.I) → ArrObj (D.C2 i i)
  tri : (i j k : D.I) → ArrObj (D.C3 i j k)

private structure TargetHom (D : DescentDatum) (x y : TargetObj D) where
  diag : (i : D.I) → ArrHom (D.C2 i i) (x.diag i) (y.diag i)
  tri : (i j k : D.I) → ArrHom (D.C3 i j k) (x.tri i j k) (y.tri i j k)

private def TargetCat (D : DescentDatum) : SmallCat where
  Obj := TargetObj D
  Hom := TargetHom D
  id x :=
    { diag := fun i =>
        { domMor := (D.C2 i i).id (x.diag i).dom
          codMor := (D.C2 i i).id (x.diag i).cod
          sq := by rw [(D.C2 i i).id_comp, (D.C2 i i).comp_id] }
      tri := fun i j k =>
        { domMor := (D.C3 i j k).id (x.tri i j k).dom
          codMor := (D.C3 i j k).id (x.tri i j k).cod
          sq := by rw [(D.C3 i j k).id_comp, (D.C3 i j k).comp_id] } }
  comp g f :=
    { diag := fun i =>
        { domMor := (D.C2 i i).comp (g.diag i).domMor (f.diag i).domMor
          codMor := (D.C2 i i).comp (g.diag i).codMor (f.diag i).codMor
          sq := by
            rw [(D.C2 i i).comp_assoc, (f.diag i).sq, ← (D.C2 i i).comp_assoc,
              (g.diag i).sq, (D.C2 i i).comp_assoc] }
      tri := fun i j k =>
        { domMor := (D.C3 i j k).comp (g.tri i j k).domMor (f.tri i j k).domMor
          codMor := (D.C3 i j k).comp (g.tri i j k).codMor (f.tri i j k).codMor
          sq := by
            rw [(D.C3 i j k).comp_assoc, (f.tri i j k).sq, ← (D.C3 i j k).comp_assoc,
              (g.tri i j k).sq, (D.C3 i j k).comp_assoc] } }
  id_comp f := by
    cases f with | mk fd ft =>
    congr
    · funext i; exact arrHom_ext ((D.C2 i i).id_comp _) ((D.C2 i i).id_comp _)
    · funext i j k; exact arrHom_ext ((D.C3 i j k).id_comp _) ((D.C3 i j k).id_comp _)
  comp_id f := by
    cases f with | mk fd ft =>
    congr
    · funext i; exact arrHom_ext ((D.C2 i i).comp_id _) ((D.C2 i i).comp_id _)
    · funext i j k; exact arrHom_ext ((D.C3 i j k).comp_id _) ((D.C3 i j k).comp_id _)
  comp_assoc h g f := by
    cases h with | mk hd ht =>
    cases g with | mk gd gt =>
    cases f with | mk fd ft =>
    congr
    · funext i; dsimp only; congr 1
      · exact (D.C2 i i).comp_assoc _ _ _
      · exact (D.C2 i i).comp_assoc _ _ _
    · funext i j k; dsimp only; congr 1
      · exact (D.C3 i j k).comp_assoc _ _ _
      · exact (D.C3 i j k).comp_assoc _ _ _

private theorem functor_eq_map {C D : SmallCat} {F G : Functor C D}
    (hFG : F = G) {a b : C.Obj} (f : C.Hom a b) :
    castHom D (congrArg (fun H => H.obj a) hFG)
      (congrArg (fun H => H.obj b) hFG) (F.map f) = G.map f := by
  subst hFG; rfl

private theorem castHom_comp_compat {C : SmallCat}
    {a1 b1 a2 b2 c1 c2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2)
    (f1 : C.Hom a1 b1) (f2 : C.Hom a2 b2)
    (g1 : C.Hom b1 c1) (g2 : C.Hom b2 c2)
    (hf : castHom C ha hb f1 = f2) (hg : castHom C hb hc g1 = g2) :
    castHom C ha hc (C.comp g1 f1) = C.comp g2 f2 := by
  subst ha; subst hb; subst hc
  dsimp only [castHom] at hf hg ⊢
  rw [hf, hg]

private theorem castHom_nat_sq {C : SmallCat}
    {a1 a2 b1 b2 c1 c2 d1 d2 : C.Obj}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2)
    (f : C.Hom a1 b1) (g : C.Hom c1 d1)
    (u1 : C.Hom a1 c1) (u2 : C.Hom a2 c2)
    (v1 : C.Hom b1 d1) (v2 : C.Hom b2 d2)
    (hu : castHom C ha hc u1 = u2) (hv : castHom C hb hd v1 = v2)
    (hsq : C.comp v1 f = C.comp g u1) :
    C.comp v2 (castHom C ha hb f) = C.comp (castHom C hc hd g) u2 := by
  subst ha; subst hb; subst hc; subst hd
  dsimp only [castHom] at hu hv ⊢
  rw [← hu, ← hv, hsq]

private def descentPhi1 (D : DescentDatum) :
    Functor (PreDescentCat D) (TargetCat D) where
  obj x :=
    { diag := fun i =>
        { dom := (D.rL i i).obj (x.obj i)
          cod := (D.rR i i).obj (x.obj i)
          arr := (x.trans i i).hom }
      tri := fun i j k =>
        { dom := (D.r13 i j k).obj ((D.rL i k).obj (x.obj i))
          cod := (D.r13 i j k).obj ((D.rR i k).obj (x.obj k))
          arr :=
            (D.C3 i j k).comp
              (castHom (D.C3 i j k) rfl
                (congrArg (fun F => F.obj (x.obj k)) (D.r23_rR i j k))
                ((D.r23 i j k).map (x.trans j k).hom))
              (castHom (D.C3 i j k)
                (congrArg (fun F => F.obj (x.obj i)) (D.r12_rL i j k))
                (congrArg (fun F => F.obj (x.obj j)) (D.r12_rR i j k))
                ((D.r12 i j k).map (x.trans i j).hom)) } }
  map {x y} m :=
    { diag := fun i =>
        { domMor := (D.rL i i).map (m.mor i)
          codMor := (D.rR i i).map (m.mor i)
          sq := m.compat i i }
      tri := fun i j k =>
        { domMor := (D.r13 i j k).map ((D.rL i k).map (m.mor i))
          codMor := (D.r13 i j k).map ((D.rR i k).map (m.mor k))
          sq := by
            have h12 : (D.C3 i j k).comp ((D.r12 i j k).map ((D.rR i j).map (m.mor j)))
                ((D.r12 i j k).map (x.trans i j).hom) =
                (D.C3 i j k).comp ((D.r12 i j k).map (y.trans i j).hom)
                ((D.r12 i j k).map ((D.rL i j).map (m.mor i))) := by
              rw [← (D.r12 i j k).map_comp, ← (D.r12 i j k).map_comp, m.compat i j]
            have h23 : (D.C3 i j k).comp ((D.r23 i j k).map ((D.rR j k).map (m.mor k)))
                ((D.r23 i j k).map (x.trans j k).hom) =
                (D.C3 i j k).comp ((D.r23 i j k).map (y.trans j k).hom)
                ((D.r23 i j k).map ((D.rL j k).map (m.mor j))) := by
              rw [← (D.r23 i j k).map_comp, ← (D.r23 i j k).map_comp, m.compat j k]
            have sq12 := castHom_nat_sq
              (congrArg (fun F => F.obj (x.obj i)) (D.r12_rL i j k))
              (congrArg (fun F => F.obj (x.obj j)) (D.r12_rR i j k))
              (congrArg (fun F => F.obj (y.obj i)) (D.r12_rL i j k))
              (congrArg (fun F => F.obj (y.obj j)) (D.r12_rR i j k))
              ((D.r12 i j k).map (x.trans i j).hom)
              ((D.r12 i j k).map (y.trans i j).hom)
              ((D.r12 i j k).map ((D.rL i j).map (m.mor i)))
              ((D.r13 i j k).map ((D.rL i k).map (m.mor i)))
              ((D.r12 i j k).map ((D.rR i j).map (m.mor j)))
              ((D.r23 i j k).map ((D.rL j k).map (m.mor j)))
              (functor_eq_map (D.r12_rL i j k) (m.mor i))
              (functor_eq_map (D.r12_rR i j k) (m.mor j))
              h12
            have sq23 := castHom_nat_sq
              rfl
              (congrArg (fun F => F.obj (x.obj k)) (D.r23_rR i j k))
              rfl
              (congrArg (fun F => F.obj (y.obj k)) (D.r23_rR i j k))
              ((D.r23 i j k).map (x.trans j k).hom)
              ((D.r23 i j k).map (y.trans j k).hom)
              ((D.r23 i j k).map ((D.rL j k).map (m.mor j)))
              ((D.r23 i j k).map ((D.rL j k).map (m.mor j)))
              ((D.r23 i j k).map ((D.rR j k).map (m.mor k)))
              ((D.r13 i j k).map ((D.rR i k).map (m.mor k)))
              rfl
              (functor_eq_map (D.r23_rR i j k) (m.mor k))
              h23
            exact ((D.C3 i j k).comp_assoc _ _ _).symm.trans
              ((congrArg (fun t => (D.C3 i j k).comp t _) sq23).trans
                (((D.C3 i j k).comp_assoc _ _ _).trans
                  ((congrArg ((D.C3 i j k).comp _) sq12).trans
                    ((D.C3 i j k).comp_assoc _ _ _).symm))) } }
  map_id x := by
    dsimp only [TargetCat, PreDescentCat]
    congr
    · funext i; congr 1
      · exact (D.rL i i).map_id _
      · exact (D.rR i i).map_id _
    · funext i j k; congr 1
      · rw [(D.rL i k).map_id, (D.r13 i j k).map_id]
      · rw [(D.rR i k).map_id, (D.r13 i j k).map_id]
  map_comp g f := by
    dsimp only [TargetCat, PreDescentCat]
    congr
    · funext i; congr 1
      · exact (D.rL i i).map_comp _ _
      · exact (D.rR i i).map_comp _ _
    · funext i j k; congr 1
      · rw [(D.rL i k).map_comp, (D.r13 i j k).map_comp]
      · rw [(D.rR i k).map_comp, (D.r13 i j k).map_comp]

private def descentPhi2 (D : DescentDatum) :
    Functor (PreDescentCat D) (TargetCat D) where
  obj x :=
    { diag := fun i =>
        { dom := (D.rL i i).obj (x.obj i)
          cod := (D.rR i i).obj (x.obj i)
          arr := castHom (D.C2 i i) rfl
            (congrArg (fun F => F.obj (x.obj i)) (D.rL_diag i))
            ((D.C2 i i).id ((D.rL i i).obj (x.obj i))) }
      tri := fun i j k =>
        { dom := (D.r13 i j k).obj ((D.rL i k).obj (x.obj i))
          cod := (D.r13 i j k).obj ((D.rR i k).obj (x.obj k))
          arr := (D.r13 i j k).map (x.trans i k).hom } }
  map {x y} m :=
    { diag := fun i =>
        { domMor := (D.rL i i).map (m.mor i)
          codMor := (D.rR i i).map (m.mor i)
          sq := by
            have hsq : (D.C2 i i).comp ((D.rL i i).map (m.mor i))
                ((D.C2 i i).id ((D.rL i i).obj (x.obj i))) =
                (D.C2 i i).comp ((D.C2 i i).id ((D.rL i i).obj (y.obj i)))
                ((D.rL i i).map (m.mor i)) := by
              rw [(D.C2 i i).comp_id, (D.C2 i i).id_comp]
            exact castHom_nat_sq
              rfl
              (congrArg (fun F => F.obj (x.obj i)) (D.rL_diag i))
              rfl
              (congrArg (fun F => F.obj (y.obj i)) (D.rL_diag i))
              ((D.C2 i i).id ((D.rL i i).obj (x.obj i)))
              ((D.C2 i i).id ((D.rL i i).obj (y.obj i)))
              ((D.rL i i).map (m.mor i)) ((D.rL i i).map (m.mor i))
              ((D.rL i i).map (m.mor i)) ((D.rR i i).map (m.mor i))
              rfl (functor_eq_map (D.rL_diag i) (m.mor i)) hsq }
      tri := fun i j k =>
        { domMor := (D.r13 i j k).map ((D.rL i k).map (m.mor i))
          codMor := (D.r13 i j k).map ((D.rR i k).map (m.mor k))
          sq := by
            rw [← (D.r13 i j k).map_comp, ← (D.r13 i j k).map_comp, m.compat i k] } }
  map_id x := by
    dsimp only [TargetCat, PreDescentCat]
    congr
    · funext i; congr 1
      · exact (D.rL i i).map_id _
      · exact (D.rR i i).map_id _
    · funext i j k; congr 1
      · rw [(D.rL i k).map_id, (D.r13 i j k).map_id]
      · rw [(D.rR i k).map_id, (D.r13 i j k).map_id]
  map_comp g f := by
    dsimp only [TargetCat, PreDescentCat]
    congr
    · funext i; congr 1
      · exact (D.rL i i).map_comp _ _
      · exact (D.rR i i).map_comp _ _
    · funext i j k; congr 1
      · rw [(D.rL i k).map_comp, (D.r13 i j k).map_comp]
      · rw [(D.rR i k).map_comp, (D.r13 i j k).map_comp]

private theorem arrObj_eq_arr {C : SmallCat} {a b : C.Obj} {f g : C.Hom a b}
    (h : ArrObj.mk a b f = ArrObj.mk a b g) : f = g := by
  cases h; rfl

private theorem targetHom_eq_of_eq {D : DescentDatum}
    {x y : (PreDescentCat D).Obj}
    (hx : (descentPhi1 D).obj x = (descentPhi2 D).obj x)
    (hy : (descentPhi1 D).obj y = (descentPhi2 D).obj y)
    (m : (PreDescentCat D).Hom x y) :
    castHom (TargetCat D) hx hy ((descentPhi1 D).map m) = (descentPhi2 D).map m := by
  have aux : ∀ (tx1 tx2 ty1 ty2 : TargetObj D) (h1 : tx1 = tx2) (h2 : ty1 = ty2)
      (u1 : TargetHom D tx1 ty1) (u2 : TargetHom D tx2 ty2),
      (∀ i, HEq (u1.diag i).domMor (u2.diag i).domMor) →
      (∀ i, HEq (u1.diag i).codMor (u2.diag i).codMor) →
      (∀ i j k, HEq (u1.tri i j k).domMor (u2.tri i j k).domMor) →
      (∀ i j k, HEq (u1.tri i j k).codMor (u2.tri i j k).codMor) →
      castHom (TargetCat D) h1 h2 u1 = u2 := by
    intro tx1 tx2 ty1 ty2 h1 h2 u1 u2 hd1 hd2 ht1 ht2
    subst h1; subst h2
    cases u1 with | mk ud1 ut1 =>
    cases u2 with | mk ud2 ut2 =>
    dsimp only at hd1 hd2 ht1 ht2
    congr
    · funext i
      cases hdi1 : ud1 i with | mk d1 c1 s1 =>
      cases hdi2 : ud2 i with | mk d2 c2 s2 =>
      have e1 := hd1 i; rw [hdi1, hdi2] at e1
      have e2 := hd2 i; rw [hdi1, hdi2] at e2
      cases eq_of_heq e1; cases eq_of_heq e2; rfl
    · funext i j k
      cases hti1 : ut1 i j k with | mk d1 c1 s1 =>
      cases hti2 : ut2 i j k with | mk d2 c2 s2 =>
      have e1 := ht1 i j k; rw [hti1, hti2] at e1
      have e2 := ht2 i j k; rw [hti1, hti2] at e2
      cases eq_of_heq e1; cases eq_of_heq e2; rfl
  exact aux _ _ _ _ hx hy ((descentPhi1 D).map m) ((descentPhi2 D).map m)
    (fun _ => HEq.rfl) (fun _ => HEq.rfl) (fun _ _ _ => HEq.rfl) (fun _ _ _ => HEq.rfl)

theorem descent_as_strict_equalizer (D : DescentDatum) :
    ∃ (E1 E2 : SmallCat) (Φ1 Φ2 : Functor E1 E2),
      Nonempty (StrictCatIso (StrictEqualizer Φ1 Φ2) (DescentCat D)) := by
  refine ⟨PreDescentCat D, TargetCat D, descentPhi1 D, descentPhi2 D, ?_⟩
  let toF : Functor (StrictEqualizer (descentPhi1 D) (descentPhi2 D)) (DescentCat D) :=
    { obj := fun x =>
        { obj := x.val.obj
          trans := x.val.trans
          diag_id := fun i => arrObj_eq_arr (congrFun (congrArg TargetObj.diag x.eq) i)
          cocycle := fun i j k =>
            arrObj_eq_arr (congrFun (congrFun (congrFun (congrArg TargetObj.tri x.eq) i) j) k) }
      map := fun u => ⟨u.val.mor, u.val.compat⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let invF : Functor (DescentCat D) (StrictEqualizer (descentPhi1 D) (descentPhi2 D)) :=
    { obj := fun x =>
        { val := ⟨x.obj, x.trans⟩
          eq := by
            dsimp only [descentPhi1, descentPhi2]
            congr 1
            · funext i; congr 1; exact x.diag_id i
            · funext i j k; congr 1; exact x.cocycle i j k }
      map := fun {x y} u =>
        { val := ⟨u.mor, u.compat⟩
          eq := targetHom_eq_of_eq (D := D) _ _
            (show (PreDescentCat D).Hom ⟨x.obj, x.trans⟩ ⟨y.obj, y.trans⟩ from ⟨u.mor, u.compat⟩) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have h_inv_to : compF invF toF = idF (StrictEqualizer (descentPhi1 D) (descentPhi2 D)) :=
    functor_ext rfl (fun _ => rfl)
  have h_to_inv : compF toF invF = idF (DescentCat D) :=
    functor_ext rfl (fun _ => rfl)
  exact ⟨{ toF := toF, invF := invF, inv_to := h_inv_to, to_inv := h_to_inv }⟩

/-! ## Part 5: Non-Degenerate Counterexample (Walking Isomorphism on `Bool`) -/

private def OneCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def WalkIsoCat : SmallCat where
  Obj := Bool
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private def constWalk (b : Bool) : Functor OneCat WalkIsoCat where
  obj _ := b
  map _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

theorem walking_iso_counterexample :
    ∃ (A B C : SmallCat) (F : Functor A C) (G : Functor B C),
      IsEmpty (StrictPullback F G).Obj ∧
      Nonempty (PseudoPullback F G).Obj ∧
      ¬ Nonempty (CatEquiv (StrictPullback F G) (PseudoPullback F G)) := by
  refine ⟨OneCat, OneCat, WalkIsoCat, constWalk false, constWalk true, ?_, ?_, ?_⟩
  · exact ⟨fun x => Bool.noConfusion x.eq⟩
  · exact ⟨⟨PUnit.unit, PUnit.unit, ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩⟩
  · rintro ⟨E⟩
    let y : (PseudoPullback (constWalk false) (constWalk true)).Obj :=
      ⟨PUnit.unit, PUnit.unit, ⟨PUnit.unit, PUnit.unit, rfl, rfl⟩⟩
    exact Bool.noConfusion (E.invF.obj y).eq

end OMA.P_mo_240026

theorem OMA.solution : type_of% @OMA.S_mo_240026.main :=
  ⟨OMA.P_mo_240026.joyal_street_isofibration,
   OMA.P_mo_240026.canonical_isofibration_replacement,
   OMA.P_mo_240026.pseudopullback_as_strict_pullback,
   OMA.P_mo_240026.descent_as_strict_equalizer,
   OMA.P_mo_240026.walking_iso_counterexample⟩
