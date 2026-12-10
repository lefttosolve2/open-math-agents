import OMAStatements.S_mo_387319
import Mathlib.Tactic

open OMA.S_mo_387319

namespace OMA.P_mo_387319

variable {D C : SmallCat}

theorem nt_ext {P Q : Presheaf C} {a b : NatTrans P Q}
    (h : ∀ c x, a.app c x = b.app c x) : a = b := by
  cases a
  cases b
  congr
  funext c x
  exact h c x

def yInv {c : C.Obj} {P : Presheaf C} (x : P.obj c) :
    NatTrans (yoneda C c) P where
  app _ h := P.map h x
  natural f h := P.map_comp f h x

theorem y_eval {c : C.Obj} {P : Presheaf C} (a : NatTrans (yoneda C c) P)
    (d : C.Obj) (h : C.Hom d c) : a.app d h = P.map h (a.app c (C.id c)) := by
  have e := a.natural h (C.id c)
  change a.app d (C.comp h (C.id c)) = _ at e
  rw [C.comp_id] at e
  exact e

def ye (c : C.Obj) (P : Presheaf C) : NatTrans (yoneda C c) P ≃ P.obj c where
  toFun a := a.app c (C.id c)
  invFun := yInv
  left_inv a := nt_ext fun d h => (y_eval a d h).symm
  right_inv x := P.map_id x

def nerveIso (F : Functor D C) (P : Presheaf C) :
    PshIso (nervePsh F P) (resPsh F P) where
  hom := {
    app d := ye (F.mapObj d) P
    natural g a := by
      change a.app _ (C.comp (C.id _) (F.mapHom g)) = _
      rw [C.id_comp]
      exact y_eval a _ _ }
  inv := {
    app d x := yInv (c := F.mapObj d) (P := P) x
    natural g x := by
      apply nt_ext
      intro c h
      exact (P.map_comp h (F.mapHom g) x).symm }
  hom_inv := nt_ext fun d a => (ye (F.mapObj d) P).left_inv a
  inv_hom := nt_ext fun d x => (ye (F.mapObj d) P).right_inv x

def uncurryLan (F : Functor D C) {Q : Presheaf D} {P : Presheaf C}
    (a : NatTrans Q (resPsh F P)) : NatTrans (lanPsh F Q) P where
  app c := Quot.lift (fun r : LanRaw F Q c => P.map r.2.2 (a.app r.1 r.2.1)) (by
    intro x y h
    cases h with
    | slide g q h =>
      dsimp
      rw [a.natural g q]
      exact (P.map_comp h (F.mapHom g) _).symm)
  natural f x := by
    induction x using Quot.ind with
    | _ r => exact P.map_comp f r.2.2 _

def curryLan (F : Functor D C) {Q : Presheaf D} {P : Presheaf C}
    (a : NatTrans (lanPsh F Q) P) : NatTrans Q (resPsh F P) :=
  NatTrans.comp (lanUnit F Q) (resPshMap F a)

def lanEquiv (F : Functor D C) (Q : Presheaf D) (P : Presheaf C) :
    NatTrans (lanPsh F Q) P ≃ NatTrans Q (resPsh F P) where
  toFun := curryLan F
  invFun := uncurryLan F
  left_inv a := by
    apply nt_ext
    intro c x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d,q,h⟩
      have e := a.natural h ((lanUnit F Q).app d q)
      change a.app c (Quot.mk _ ⟨d,q,C.comp h (C.id _)⟩) = _ at e
      rw [C.comp_id] at e
      exact e.symm
  right_inv a := nt_ext fun d q => P.map_id _

def lanAdj (F : Functor D C) :
    PshAdjunction (lanPsh F) (lanPshMap F) (resPsh F) (resPshMap F) where
  homEquiv := lanEquiv F
  natural_left _ _ := rfl
  natural_right _ _ := rfl

def nerveEquiv (F : Functor D C) (Q : Presheaf D) (P : Presheaf C) :
    NatTrans Q (resPsh F P) ≃ NatTrans Q (nervePsh F P) where
  toFun a := NatTrans.comp a (nerveIso F P).inv
  invFun a := NatTrans.comp a (nerveIso F P).hom
  left_inv a := nt_ext fun d q => (ye (F.mapObj d) P).right_inv (a.app d q)
  right_inv a := nt_ext fun d q => (ye (F.mapObj d) P).left_inv (a.app d q)

def nerveAdj (F : Functor D C) :
    PshAdjunction (lanPsh F) (lanPshMap F) (nervePsh F) (nervePshMap F) where
  homEquiv Q P := (lanEquiv F Q P).trans (nerveEquiv F Q P)
  natural_left _ _ := rfl
  natural_right a b := by
    apply nt_ext
    intro d q
    apply nt_ext
    intro c h
    exact b.natural h _ |>.symm

def ranForward (F : Functor D C) {P : Presheaf C} {Q : Presheaf D}
    (a : NatTrans (resPsh F P) Q) : NatTrans P (ranPsh F Q) where
  app c x := {
    app d h := a.app d (P.map h x)
    natural {d₁ d₂} g h := by
      change C.Hom (F.mapObj d₂) c at h
      change a.app _ (P.map (C.comp (F.mapHom g) h) x) = _
      rw [P.map_comp]
      exact a.natural g _ }
  natural f x := by
    apply nt_ext
    intro d h
    exact congrArg (a.app d) (P.map_comp h f x).symm

def ranBackward (F : Functor D C) {P : Presheaf C} {Q : Presheaf D}
    (a : NatTrans P (ranPsh F Q)) : NatTrans (resPsh F P) Q where
  app d x := (a.app (F.mapObj d) x).app d (C.id (F.mapObj d))
  natural g x := by
    have e := a.natural (F.mapHom g) x
    have e' := congrArg (fun t => t.app _ (C.id _)) e
    change _ = (a.app _ x).app _ (C.comp (C.id _) (F.mapHom g)) at e'
    rw [C.id_comp] at e'
    have e'' := (a.app _ x).natural g (C.id _)
    change (a.app _ x).app _ (C.comp (F.mapHom g) (C.id _)) = _ at e''
    rw [C.comp_id] at e''
    exact e'.trans e''

def ranAdj (F : Functor D C) :
    PshAdjunction (resPsh F) (resPshMap F) (ranPsh F) (ranPshMap F) where
  homEquiv Q P := {
    toFun := ranForward F
    invFun := ranBackward F
    left_inv a := nt_ext fun d x => congrArg (a.app d) (Q.map_id x)
    right_inv a := by
      apply nt_ext
      intro c x
      apply nt_ext
      intro d h
      change C.Hom (F.mapObj d) c at h
      have e := congrArg (fun t => t.app d (C.id _)) (a.natural h x)
      change _ = (a.app c x).app d (C.comp (C.id _) h) at e
      rw [C.id_comp] at e
      exact e }
  natural_left a b := by
    apply nt_ext
    intro c x
    apply nt_ext
    intro d h
    exact congrArg (b.app d) (a.natural h x)
  natural_right _ _ := rfl

def extendIso (F : Functor D C) (d : D.Obj) :
    PshIso (lanPsh F (yoneda D d)) (yoneda C (F.mapObj d)) where
  hom := uncurryLan F {
    app _ h := F.mapHom h
    natural g h := F.map_comp g h }
  inv := {
    app c h := Quot.mk _ ⟨d,D.id d,h⟩
    natural _ _ := rfl }
  hom_inv := by
    apply nt_ext
    intro c x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨e,g,h⟩
      change D.Hom e d at g
      change Quot.mk (LanRel F (yoneda D d) c) ⟨d,D.id d,C.comp h (F.mapHom g)⟩ = Quot.mk (LanRel F (yoneda D d) c) ⟨e,g,h⟩
      have eq := Quot.sound (LanRel.slide (Q := yoneda D d) g (D.id d) h)
      change Quot.mk (LanRel F (yoneda D d) c) ⟨e,D.comp g (D.id d),h⟩ = _ at eq
      rw [D.comp_id] at eq
      exact eq.symm
  inv_hom := by
    apply nt_ext
    intro c h
    change C.Hom c (F.mapObj d) at h
    change C.comp h (F.mapHom (D.id d)) = h
    rw [F.map_id, C.comp_id]

def coprodInl (P Q : Presheaf C) : NatTrans P (coprodPsh P Q) where
  app _ := Sum.inl
  natural _ _ := rfl

def coprodInr (P Q : Presheaf C) : NatTrans Q (coprodPsh P Q) where
  app _ := Sum.inr
  natural _ _ := rfl

def coproductIso (F : Functor D C) (P Q : Presheaf D) :
    PshIso (lanPsh F (coprodPsh P Q)) (coprodPsh (lanPsh F P) (lanPsh F Q)) where
  hom := {
    app c := Quot.lift (fun r : LanRaw F (coprodPsh P Q) c =>
      match r.2.1 with
      | Sum.inl p => Sum.inl (Quot.mk (LanRel F P c) ⟨r.1,p,r.2.2⟩)
      | Sum.inr q => Sum.inr (Quot.mk (LanRel F Q c) ⟨r.1,q,r.2.2⟩)) (by
        intro x y h
        cases h with
        | slide g z h =>
          cases z with
          | inl p => exact congrArg Sum.inl (Quot.sound (LanRel.slide (Q := P) g p h))
          | inr q => exact congrArg Sum.inr (Quot.sound (LanRel.slide (Q := Q) g q h)))
    natural f x := by
      induction x using Quot.ind with
      | _ r =>
        rcases r with ⟨d,z,h⟩
        cases z <;> rfl }
  inv := {
    app c := Sum.elim ((lanPshMap F (coprodInl P Q)).app c)
      ((lanPshMap F (coprodInr P Q)).app c)
    natural f x := by
      cases x with
      | inl p => exact (lanPshMap F (coprodInl P Q)).natural f p
      | inr q => exact (lanPshMap F (coprodInr P Q)).natural f q }
  hom_inv := by
    apply nt_ext
    intro c x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d,z,h⟩
      cases z <;> rfl
  inv_hom := by
    apply nt_ext
    intro c x
    cases x with
    | inl p => induction p using Quot.ind; rfl
    | inr q => induction q using Quot.ind; rfl

theorem ff_unit (F : Functor D C) (ff : FullFaithful F) (Q : Presheaf D) :
    IsPshIso (lanUnit F Q) := by
  have map_eq (a b : D.Obj) (h : C.Hom (F.mapObj a) (F.mapObj b)) :
      F.mapHom ((ff.homEquiv a b).symm h) = h := by
    rw [← ff.toFun_eq, Equiv.apply_symm_apply]
  have comp_eq (a b c : D.Obj) (g : D.Hom a b) (h : C.Hom (F.mapObj b) (F.mapObj c)) :
      (ff.homEquiv a c).symm (C.comp (F.mapHom g) h) =
        D.comp g ((ff.homEquiv b c).symm h) := by
    apply (ff.homEquiv a c).injective
    rw [Equiv.apply_symm_apply, ff.toFun_eq, F.map_comp, map_eq]
  let inv : NatTrans (resPsh F (lanPsh F Q)) Q := {
    app d := Quot.lift (fun r : LanRaw F Q (F.mapObj d) =>
      Q.map ((ff.homEquiv d r.1).symm r.2.2) r.2.1) (by
        intro x y h
        cases h with
        | slide g q h =>
          dsimp
          rw [← Q.map_comp]
          congr 1
          apply (ff.homEquiv _ _).injective
          rw [Equiv.apply_symm_apply, ff.toFun_eq, F.map_comp, map_eq])
    natural g x := by
      induction x using Quot.ind with
      | _ r =>
        change Q.map ((ff.homEquiv _ _).symm (C.comp (F.mapHom g) r.2.2)) r.2.1 = _
        rw [comp_eq, Q.map_comp] }
  refine ⟨inv, ?_, ?_⟩
  · apply nt_ext
    intro d q
    change Q.map ((ff.homEquiv d d).symm (C.id _)) q = q
    have h : (ff.homEquiv d d).symm (C.id _) = D.id d := by
      apply (ff.homEquiv d d).injective
      rw [Equiv.apply_symm_apply, ff.toFun_eq, F.map_id]
    rw [h, Q.map_id]
  · apply nt_ext
    intro d x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨e,q,h⟩
      change Quot.mk (LanRel F Q (F.mapObj d)) ⟨d,Q.map ((ff.homEquiv d e).symm h) q,C.id _⟩ = Quot.mk (LanRel F Q (F.mapObj d)) ⟨e,q,h⟩
      have eq := Quot.sound (LanRel.slide (F := F) (Q := Q) ((ff.homEquiv d e).symm h) q (C.id (F.mapObj d)))
      rw [C.id_comp, map_eq] at eq
      exact eq

theorem collapse_no : ¬ HasRightAdjoint collapseFunctor := by
  rintro ⟨⟨G,A⟩⟩
  have a : PLift (true = G.mapObj ()) := (A.homEquiv true ()) ()
  have b : PLift (false = G.mapObj ()) := (A.homEquiv false ()) ()
  cases a.down.trans b.down.symm

theorem incl_no : ¬ HasRightAdjoint inclFunctor := by
  rintro ⟨⟨G,A⟩⟩
  have h : PLift (true = false) := (A.homEquiv () false).symm ()
  cases h.down

def inclFF : FullFaithful inclFunctor where
  homEquiv a b := {
    toFun := inclFunctor.mapHom
    invFun _ := ()
    left_inv x := by cases x; rfl
    right_inv x := by cases x; rfl }
  toFun_eq _ := rfl

theorem collapse_unit_no : ¬ IsPshIso (lanUnit collapseFunctor (yoneda Discrete2Cat true)) := by
  rintro ⟨inv,_,_⟩
  have x : (resPsh collapseFunctor (lanPsh collapseFunctor (yoneda Discrete2Cat true))).obj false :=
    Quot.mk _ ⟨true,Discrete2Cat.id true,()⟩
  have h : PLift (false = true) := inv.app false x
  cases h.down

end OMA.P_mo_387319

open OMA.P_mo_387319

theorem OMA.solution : type_of% @OMA.S_mo_387319.main := by
  exact ⟨fun C c P => ⟨ye c P⟩,
    fun D C F P => ⟨nerveIso F P⟩,
    fun D C F => ⟨⟨lanAdj F⟩,⟨nerveAdj F⟩,⟨ranAdj F⟩⟩,
    fun D C F d => ⟨extendIso F d⟩,
    fun D C F P Q => ⟨coproductIso F P Q⟩,
    fun D C F ff Q => ff_unit F ff Q,
    ⟨collapse_no,incl_no,⟨inclFF⟩⟩,collapse_unit_no⟩
